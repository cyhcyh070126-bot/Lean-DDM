"""Read the animated image track, independently of the poster and video."""
from struct import unpack_from


def check_loop(path, dimensions, seconds=20, fps=60):
    data = path.read_bytes()

    def check(test, message):
        if not test:
            raise ValueError(f"{path}: {message}")

    def boxes(buf):
        index = 0
        while index < len(buf):
            length, tag = unpack_from(">I4s", buf, index)
            check(8 <= length <= len(buf)-index, "Invalid box length")
            yield tag, buf[index+8:index+length]
            index += length

    def one(buf, key):
        matches = [p for tag, p in boxes(buf) if tag == key]
        check(len(matches) == 1, f"Expected one {key!r} box")
        return matches[0]

    check(len(data) < 10_000_000, "Image transfer budget exceeded")
    check(one(data, b"ftyp")[:4] == b"avis", "Expected an AVIF sequence")
    movie = one(data, b"moov")
    track = one(movie, b"trak")
    tk = one(track, b"tkhd")
    check(tk[0] == 1 and unpack_from(">Q", tk, 28)[0] == 2**63-1, "Finite repetition")
    check(unpack_from(">II", tk, len(tk)-8) == tuple(n << 16 for n in dimensions),
          "Image dimensions changed")
    edit = one(one(track, b"edts"), b"elst")
    scale, total = unpack_from(">II", one(movie, b"mvhd"), 12)
    check(unpack_from(">IIII", edit) == (1, 1, seconds*scale, 0) and total == scale*seconds,
          "Expected one repeating edit spanning a full turn")
    media = one(track, b"mdia")
    check(one(media, b"hdlr")[8:12] == b"pict", "Missing image handler")
    scale, total = unpack_from(">II", one(media, b"mdhd"), 12)
    table = one(one(media, b"minf"), b"stbl")
    check(one(table, b"stsd")[12:16] == b"av01", "Missing AV1 samples")
    runs, count, step = unpack_from(">III", one(table, b"stts"), 4)
    check(runs == 1 and scale == fps*step > 0 and total == seconds*scale
          and count == fps*seconds and total == count*step, "Incorrect timing")
    lengths = one(table, b"stsz")
    check(unpack_from(">II", lengths, 4) == (0, count), "Sample count mismatch")
    sizes = unpack_from(f">{count}I", lengths, 12)
    check(min(sizes) > 0 and sum(sizes) == len(one(data, b"mdat")), "Incomplete sequence")
    print(f"{path.name}: {dimensions}, {count} images in {seconds} s, {len(data):,} bytes")

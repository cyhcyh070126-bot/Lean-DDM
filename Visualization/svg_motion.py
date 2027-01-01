"""Derive a second, script-free SVG timeline from the same projected key poses.

Both versions have a native path and a native text element for every original
stroke group and label. The compact CSS table shares only identical motions.
"""
from decimal import Decimal
import re
import xml.etree.ElementTree as ET

NS = "http://www.w3.org/2000/svg"
SVG = "{" + NS + "}"
GUARD = '@supports (d:path("M0 0")){'
FAST = "(update: fast) and (prefers-reduced-transparency: no-preference)"


def require(test, reason):
    if not test:
        raise ValueError(reason)


def timeline(values, field):
    """Convert a closed linear trajectory. Displacements use SVG user units."""
    start = values[0]
    n = len(values) - 1
    require(n == 28 and values[-1] == start, "Expected one closed orbit")
    if field == "d":
        # Different command lists force discrete jumps in SVG path animation.
        shapes = {re.sub(r"-?\d+(?:\.\d+)?", "#", d).replace(" ", "") for d in values}
        require(len(shapes) == 1, "Incompatible path commands between poses")
    result = []
    for i, value in enumerate(values[:-1]):
        stop = "0%,100%" if i == 0 else f"{100*i/n:.8f}%"
        if field == "d":
            require(re.fullmatch(r"[MmCcLlHhqQ0-9 .-]+", value), "Unexpected path command")
            pose = f'd:path("{value}")'
        else:
            delta = Decimal(value) - Decimal(start)
            pose = f"transform:translateY({delta:f}px)"
        result.append(stop + "{" + pose + "}")
    return "".join(result)


def vector_motion(source):
    """Keep the first pose usable even if a viewer ignores animation styles."""
    ET.register_namespace("", NS)
    root = ET.fromstring(source)
    unique = {}
    for item in root.iter():
        if item.tag not in (SVG+"text", SVG+"path"):
            continue
        field = "y" if item.tag == SVG+"text" else "d"
        anim, = item
        require(anim.tag == SVG+"animate" and anim.get("attributeName") == field
                and anim.get("dur") == "20s" and anim.get("repeatCount") == "indefinite"
                and anim.get("calcMode", "linear") == "linear"
                and not ({"begin", "keyTimes", "keySplines"} & set(anim.attrib)),
                "Nonuniform animation")
        values = anim.attrib["values"].split(";")
        require(item.get(field) == values[0], "Incorrect base position")
        rule = timeline(values, field)
        name = unique.setdefault(rule, f"k{len(unique)}")
        item.set("class", name)
        item.remove(anim)
    style = ET.Element(SVG+"style")
    # Use a single time base for the leaders, text and graph. Put the animations
    # behind the same condition so old renderers can display the complete poster.
    keys = [f"@keyframes {name}{{{rule}}}" for rule, name in unique.items()]
    bind = [f".{name}{{animation:{name} 20s linear infinite}}" for name in unique.values()]
    style.text = "\n" + "\n".join([*keys, GUARD, *bind, "}"]) + "\n"
    style.tail = "\n"
    root.insert(2, style)
    result = ET.tostring(root, encoding="utf-8") + b"\n"
    require(len(result) < 10_000_000, "SVG is too large for inline display")
    return result


def verify_motion(source, data):
    """Read back every path, pen, key time and baseline against the reference."""
    old, new = ET.fromstring(source), ET.fromstring(data)
    style, = new.findall(SVG+"style")
    keys, bindings = style.text.strip().split("\n" + GUARD + "\n")
    rules = {}
    for line in keys.splitlines():
        match = re.fullmatch(r"@keyframes (k\d+)\{(.+)\}", line)
        require(match and match[1] not in rules, "Malformed or repeated track")
        rules[match[1]] = re.findall(r"([0-9.%,]+)\{([^{}]+)\}", match[2])
        require(len(rules[match[1]]) == 28, "Incomplete turn")
    require(bindings == "".join(f".{k}{{animation:{k} 20s linear infinite}}\n" for k in rules) + "}",
            "A track has a different phase or duration")
    used = set()
    new.remove(style)
    for node, ref in zip(new.iter(), (n for n in old.iter() if n.tag != SVG+"animate"), strict=True):
        require(node.tag == ref.tag and node.text == ref.text, "Element or label changed")
        attrs = dict(node.attrib)
        if node.tag in (SVG+"path", SVG+"text"):
            key = attrs.pop("class")
            used.add(key)
            seq = ref.find(SVG+"animate").attrib["values"].split(";")
            require(len(seq) == 29 and seq[-1] == seq[0], "Open reference trajectory")
            for j, (at, prop) in enumerate(rules[key]):
                if j:
                    require(at.endswith("%") and abs(float(at[:-1])*28 - 100*j) < 2e-7, "Pose time")
                else:
                    require(at == "0%,100%", "Loop seam")
                if node.tag == SVG+"path":
                    require(prop == f'd:path("{seq[j]}")', "Projected path changed")
                else:
                    shift = re.fullmatch(r"transform:translateY\(([-0-9.]+)px\)", prop)
                    require(shift and Decimal(shift[1]) + Decimal(attrs["y"]) == Decimal(seq[j]),
                            "Label lost its anchor")
        require(attrs == ref.attrib, "Base geometry, type or stroke changed")
    require(used == set(rules) and used and data == vector_motion(source), "Stale animation")


def check_picture(block, base, width, still):
    """Check source precedence, including browsers without the fast media query."""
    markup = re.sub(r"<(source|img)\b([^>]*?)/?>", r"<\1\2/>", block.strip())
    picture = ET.fromstring("<picture>" + markup + "</picture>")
    narrow = f"(max-width: {width}px)"
    reduce = "(prefers-reduced-motion: reduce)"
    order = [(f"{reduce} and {narrow}", still.format("-mobile")),
             (reduce, still.format("")),
             (f"{FAST} and {narrow}", "-motion-mobile.svg"),
             (FAST, "-motion.svg"),
             (narrow, "-mobile.svg")]
    require(len(picture) == len(order)+1, "Unexpected picture source")
    for element, (media, suffix) in zip(picture[:-1], order, strict=True):
        expect = {"media": media, "srcset": base + suffix}
        if not media.startswith(reduce):
            expect["type"] = "image/svg+xml"
        require(element.tag == "source" and element.attrib == expect, "Check source order or media")
    img = picture[-1]
    require(img.tag == "img" and img.get("src") == base + ".svg" and img.get("alt", "").strip()
            and set(img.attrib) <= {"alt", "src", "width"}, "Check the vector fallback and alternative text")


if __name__ == "__main__":
    from pathlib import Path
    directory = Path(__file__).resolve().parents[1] / "docs" / "figures"
    for suffix in ("", "-mobile"):
        reference = (directory / f"proof-graph{suffix}.svg").read_bytes()
        motion = vector_motion(reference)
        verify_motion(reference, motion)
        file = directory / f"proof-graph-motion{suffix}.svg"
        if not file.exists() or file.read_bytes() != motion:
            file.write_bytes(motion)
        print(file.name, len(motion))

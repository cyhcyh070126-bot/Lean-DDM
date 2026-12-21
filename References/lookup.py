"""Compare one public registry response with its recorded metadata."""
from pathlib import Path
from urllib.parse import quote
from urllib.request import Request, urlopen
import argparse
import csv
import json


def current(doi, provider):
    ident = quote(doi, safe="/")
    if provider == "Crossref":
        url = "https://api.crossref.org/works/" + ident
    elif provider == "DataCite":
        url = "https://api.datacite.org/dois/" + ident
    else:
        raise ValueError(provider)
    req = Request(url, headers={"User-Agent": "LeanDDM-reference-check/1.0"})
    with urlopen(req, timeout=25) as f:
        response = json.load(f)
    if provider == "DataCite":
        v = response["data"]["attributes"]
        return v["doi"], v["titles"][0]["title"], v["publicationYear"], "", ""
    v = response["message"]

    def changes(field):
        return " | ".join(x["type"] + " " + x["DOI"].lower() for x in v.get(field, []))

    return (v["DOI"], v["title"][0], v["issued"]["date-parts"][0][0],
            changes("update-to"), changes("updated-by"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("doi", help="identifier in doi_registry.csv")
    doi = parser.parse_args().doi.lower()
    with Path(__file__).with_name("doi_registry.csv").open(encoding="utf8", newline="") as f:
        entry = next((r for r in csv.DictReader(f) if r["doi"] == doi), None)
    if not entry:
        parser.error("Identifier is outside this snapshot")
    fields = ["canonical_doi", "title", "issued_year", "updates", "updated_by"]
    changes = {}
    for field, item in zip(fields, current(doi, entry["registry"]), strict=True):
        value = " ".join(str(item or "").split())
        if field == "canonical_doi":
            value = value.lower()
        saved = entry[field].lower() if field == "canonical_doi" else entry[field]
        if saved != value:
            changes[field] = {"saved": saved, "live": value}
    print(json.dumps({"doi": doi, "differences": changes}, ensure_ascii=False, indent=2))
    if changes:
        raise SystemExit("Review the changed fields before updating the citation.")

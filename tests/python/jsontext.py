"""Exact JSON (de)serialisation for tests: numbers stay Decimal."""

import json
from decimal import Decimal


def load(text):
    return json.loads(text, parse_float=Decimal, parse_int=Decimal)


def dump(v) -> str:
    if isinstance(v, bool) or v is None:
        return json.dumps(v)
    if isinstance(v, Decimal):
        t = format(v, "f") if -30 <= v.adjusted() <= 30 or v.is_zero() else str(v)
        return t
    if isinstance(v, (int, float)):
        return repr(v)
    if isinstance(v, str):
        return json.dumps(v)
    if isinstance(v, list):
        return "[" + ",".join(dump(x) for x in v) + "]"
    if isinstance(v, dict):
        return "{" + ",".join(json.dumps(k) + ":" + dump(x) for k, x in v.items()) + "}"
    raise TypeError(type(v))

"""A minimal stand-in for Fusion's `adsk` package, for tests only.

It implements just the API surface `fsae_export.fusion_adapter` and
`fsae_export.tagging` use, with the same names and Python return shapes
(tuples for methods with out-arguments). Lengths are centimetres, as in Fusion.
It cannot prove the adapter works in real Fusion; `fusion/FSAESelfTest` does that.
"""

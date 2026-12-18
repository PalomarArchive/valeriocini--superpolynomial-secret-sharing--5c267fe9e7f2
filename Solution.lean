module

public import Words

/-!
# Proof of the advertised statement

The proof development lives in the `Words` library and `PrefixSwap`.
`Secrets.theorem_one_asymptotic` is proved in `Words/Asymptotic.lean` from the
fixed-loss form `Secrets.theorem_one` in `Words/Theorem.lean`. Comparator checks
that it has exactly the statement in `Challenge.lean`, over identical
definitions, and uses only the permitted axioms.
-/

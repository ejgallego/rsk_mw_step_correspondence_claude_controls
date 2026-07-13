import Verso
import VersoManual
import VersoBlueprint

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Segments and multisegments (§2.1)" =>

This chapter collects the basic combinatorial vocabulary from §2.1 of the
paper (`RSK040521.tex`). Everything downstream — the depth function, one step
of RSK, the Mœglin–Waldspurger step, and finally Proposition 3.3(2) — is
phrased in these terms.

:::group "foundations"
Basic vocabulary: segments, the order $`\ll`, multisegments, and ladders.
:::

:::definition "segment" (parent := "foundations") (tags := "formalized")
A *segment* $`\Delta` is a set of integers of the form
$`[a,b]=\{n\in\mathbb{Z}: a\le n\le b\}` with $`a\le b`. We write
$`b(\Delta)=a` for its begin and $`e(\Delta)=b` for its end, and we set
$`{}^{-}\Delta=[a+1,b]` (empty when $`a=b`) and
$`\overset{\leftarrow}{\Delta}=[a-1,b-1]`.

*Lean*: the structure `Segment` (fields `b`, `e`, `isValid : b ≤ e`) in
`RSKStep/Defs/Segment.lean`, with `Segment.lshift` for
$`\overset{\leftarrow}{\Delta}`. The truncation $`{}^{-}\Delta` is *not yet
formalized*; it is needed for the Mœglin–Waldspurger step. Since
$`{}^{-}\Delta` can be empty, it does not always yield a `Segment` — plan for
an `Option Segment`-valued operation or work with `m ↦ m^†` directly on
multisets.
:::

:::definition "seg_order" (parent := "foundations") (tags := "formalized")
For two {uses "segment"}[]s we write $`\Delta_1\ll\Delta_2` when
$`b(\Delta_1)<b(\Delta_2)` and $`e(\Delta_1)<e(\Delta_2)`. This is a strict
partial order on the set $`\operatorname{Seg}` of all segments. Two segments
are $`\ll`-incomparable exactly when one contains the other.

*Lean*: `Segment.ll` (notation `≪`) in `RSKStep/Defs/Segment.lean`; the
lemmas `ll_trans`, `ll_asymm`, `nested_of_not_ll`, and `lshift_ll_iff` are in
`RSKStep/Lemmas/Segment.lean`.
:::

:::definition "multisegment" (parent := "foundations") (tags := "formalized")
A *multisegment* is a finite multiset of {uses "segment"}[]s,
$`\mathfrak{m}=\sum_{i\in I}\Delta_i`; the set of multisegments is the ordered
monoid $`\mathfrak{M}=\mathbb{N}(\operatorname{Seg})`. For
$`\mathfrak{m}\ne 0` we write
$`\min\mathfrak{m}=\min_{i\in I} b(\Delta_i)`, and
$`|\mathfrak{m}|=\sum_{i\in I}|\Delta_i|` for its size.

*Lean*: `Multiset Segment` in `RSKStep`. The quantity
$`\min\mathfrak{m}` is `minB` in `RSKStep/Defs/MW.lean` (junk value `0` for
$`\mathfrak{m}=0`); it appears in the standing hypothesis
$`\min\mathfrak{m}<\min\lambda(\mathfrak{m})` of Proposition 3.3
and throughout the Mœglin–Waldspurger algorithm.
:::

:::definition "ladder" (parent := "foundations") (tags := "formalized")
A *ladder* is a nonzero {uses "multisegment"}[] of the form
$`\lambda=\sum_{i=0}^{k}\Delta_i` with $`\Delta_i\ll\Delta_{i-1}` for
$`i=1,\dots,k` (see {uses "seg_order"}[]). This expression is unique and is
called the *standard form* of the ladder.

*Lean*: `IsLadder` and `standardList` in `RSKStep/Defs/Ladder.lean`
(`standardList_ll`, `standardList_of_desc`, … in `RSKStep/Lemmas/Ladder.lean`).
:::

import Verso
import VersoManual
import VersoBlueprint

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Mœglin–Waldspurger and Proposition 3.3(2) (§3)" =>

This chapter contains the Mœglin–Waldspurger vocabulary from §3.1 of the
paper and the target statement, *Proposition 3.3* (`lem: main2`), parts (1)
and (2). Part (2) is the goal of this Blueprint; part (1) is a stated
ingredient of its proof. (Lemma 3.1 (`lem: pre1`) is *not* needed for parts
(1)–(2) — it enters only in part (3) — so it is deliberately left out of this
dependency graph.)

Throughout, $`\mathfrak{m}=\sum_{i\in I}\Delta_i\ne 0` and we assume the
standing hypothesis $`\min\mathfrak{m}<\min\lambda(\mathfrak{m})`.

The leading-segment vocabulary and Proposition 3.3(1) are formalized: the
definitions in `RSKStep/Defs/MW.lean`, the proofs in `RSKStep/Lemmas/MW.lean`;
the remaining nodes are not formalized yet.

:::group "mw_core"
The Mœglin–Waldspurger step, distinguished indices, and Proposition 3.3.
:::

:::definition "mw_leading" (parent := "mw_core") (tags := "formalized") (effort := "medium") (priority := "high")
(§3.1, `sec: MW`.) For a nonzero {uses "multisegment"}[]
$`\mathfrak{m}=\sum_{i\in I}\Delta_i`, choose $`i_1\in I` with
$`b(\Delta_{i_1})=\min\mathfrak{m}` and $`e(\Delta_{i_1})` minimal, and
greedily continue: given $`i_j`, pick $`i_{j+1}` with
$`\Delta_{i_j}\ll\Delta_{i_{j+1}}` (see {uses "seg_order"}[]),
$`b(\Delta_{i_{j+1}})=b(\Delta_{i_j})+1`, and $`e(\Delta_{i_{j+1}})` minimal,
stopping (at some $`k\ge 1`) when no such index exists. Set
$$`\Delta^{\circ}(\mathfrak{m})=[\min\mathfrak{m},\ \min\mathfrak{m}+k-1].`
The set $`I^{*}=\{i_1,\dots,i_k\}` is called a *set of leading indices* of
$`\mathfrak{m}`; it is not unique, but the multiset
$`\{\Delta_{i_1},\dots,\Delta_{i_k}\}` depends only on $`\mathfrak{m}`. We
write $`i^{*}_{\min}=i_1`, $`i^{*}_{\max}=i_k`, and
$`i\mapsto i^{+}`, $`i\mapsto i^{-}` for the successor and predecessor along
$`I^{*}`.

*Lean*: `minB` ($`\min\mathfrak{m}`) and the inductive predicate
`IsLeading m s` ("$`s` is one of the leading segments
$`\Delta_{i_1},\dots,\Delta_{i_k}`") in `RSKStep/Defs/MW.lean`, with
`IsLeading.mem` and `exists_isLeading` in `RSKStep/Lemmas/MW.lean`. The greedy
recursion producing the *list* of leading segments (so that $`+`/$`-` are
list successors) is `leadingList` in `RSKStep/Defs/MW.lean`, built from
`firstLeading?` ($`\Delta_{i_1}`) and `nextLeading?` ($`\Delta_{i_j}\mapsto
\Delta_{i_{j+1}}`); it is certified against `IsLeading` by
`isLeading_iff_mem_leadingList` in `RSKStep/Lemmas/MW.lean`, with
`leadingList_isChain` (consecutive entries are greedy successors) and
`leadingList_getElem_b` ($`b(\Delta_{i_{j+1}})=\min\mathfrak{m}+j`, so
$`\Delta^{\circ}(\mathfrak{m})=[\min\mathfrak{m},\min\mathfrak{m}+k-1]` with
$`k` the list length). For Proposition 3.3(2), "is a set of leading indices
for $`\mathfrak{m}'`" must still be stated without fixing the greedy choice.
:::

:::definition "mw_dagger" (parent := "mw_core") (tags := "todo") (effort := "small") (priority := "high")
(Equation `def: *`.) With $`I^{*}` a set of leading indices as in
{uses "mw_leading"}[], set
$$`\Delta_i^{*}=\begin{cases}{}^{-}\Delta_i & i\in I^{*},\\
\Delta_i & \text{otherwise,}\end{cases}`
using the truncation of {uses "segment"}[], and define
$`\mathfrak{m}^{\dagger}=\sum_{i\in I}\Delta_i^{*}\in\mathfrak{M}`,
discarding empty summands. The Mœglin–Waldspurger step is
$`\mathcal{MW}(\mathfrak{m})=(\mathfrak{m}^{\dagger},\Delta^{\circ}(\mathfrak{m}))`.

*Lean*: not yet formalized.
:::

:::definition "nondegenerate" (parent := "mw_core") (tags := "formalized") (effort := "small")
$`\mathfrak{m}` is *non-degenerate* if $`\Delta_i^{*}\ne\emptyset` for all
$`i\in I` (see {uses "mw_dagger"}[]); equivalently, no $`\Delta_i` equals
$`[\min\mathfrak{m},\min\mathfrak{m}]`.

*Lean*: `Nondegenerate` in `RSKStep/Defs/MW.lean`, via the equivalent
segment-level characterization $`[\min\mathfrak{m},\min\mathfrak{m}]\notin\mathfrak{m}`
(so it does not depend on {uses "mw_dagger"}[]).
:::

:::definition "distinguished" (parent := "mw_core") (tags := "formalized") (effort := "small") (priority := "high")
(§3.2, before `lem: main2`.) Fix admissible enumerations as in
{uses "k_step"}[]. An index $`i\in I` is *special* if $`i\in I^{\natural}`,
and *distinguished* if $`i\in I^{\natural}` or
$`\Delta_i\ne\Delta_{i^{\vee}}` (see {uses "vee_involution"}[]) — that is,
$`i` is the last index in its fiber carrying its segment value. These notions
depend on the chosen admissible enumerations. For every $`i\in I` there is a
unique distinguished $`j\in I` with $`\Delta_i=\Delta_j` and
$`\mathfrak{d}(i)=\mathfrak{d}(j)`.

*Lean*: `DistinguishedPos` in `RSKStep/Defs/MW.lean` — in the `fiberList`
picture, position $`r` in `fiberList m k` is distinguished iff $`r` is the
last position of its segment value, stated via `getElem?`:
`(fiberList m k)[r]? ≠ none ∧ (fiberList m k)[r]? ≠ (fiberList m k)[r+1]?`.
:::

:::definition "sharp_index" (parent := "mw_core") (tags := "formalized") (effort := "small") (priority := "high")
For $`i\in I^{*}` (see {uses "mw_leading"}[]), let $`i^{\#}\in I` be the
{uses "distinguished"}[] index such that $`b(\Delta_i)=b(\Delta_{i^{\#}})`,
$`\mathfrak{d}_{\mathfrak{m}}(i)=\mathfrak{d}_{\mathfrak{m}}(i^{\#})` (see
{uses "depth"}[]), and $`e(\Delta_{i^{\#}})` is minimal with respect to these
properties. (It exists: the unique distinguished index carrying
$`\Delta_i` is a candidate.)

*Lean*: `sharpPos` and `sharpDer` in `RSKStep/Defs/MW.lean` — in the
`fiberList` picture $`i^{\#}` is `sharpPos m k a`, the last position in the
depth-$`k` fiber whose begin equals $`a = b(\Delta_i)`, and `sharpDer m s` is
the derived segment $`\Delta'_{i^{\#}}` it produces. Certified in
`RSKStep/Lemmas/MW.lean`: `sharpPos_spec` (in range, begin $`a`, last such),
`sharpPos_e_min` (minimal end), `distinguishedPos_sharpPos` (it is
distinguished); under the standing hypothesis, for a leading segment:
`sharpPos_add_one_lt_length` (not last in its fiber, via
{uses "prop_main2_1"}[]), `sharpDer_b` and `sharpDer_e_le` (the paper's
`eq: dist`), and `sharpDer_mem_der` ($`I_{\sharp}\subset I'`).
:::

:::proposition "prop_main2_1" (parent := "mw_core") (tags := "formalized") (effort := "medium") (priority := "high")
*Proposition 3.3(1)* (`lem: main2`). Suppose $`\mathfrak{m}\ne 0` and
$`\min\mathfrak{m}<\min\lambda(\mathfrak{m})` (see {uses "k_step"}[]). Then
for any $`i\in I^{*}` (see {uses "mw_leading"}[]) there exists $`j\in I` such
that $`b(\Delta_j)>b(\Delta_i)` and
$`\mathfrak{d}_{\mathfrak{m}}(i)=\mathfrak{d}_{\mathfrak{m}}(j)` (see
{uses "depth"}[]). In particular, $`I^{*}\cap I^{\natural}=\emptyset` and
$`\mathfrak{m}` is {uses "nondegenerate"}[].

*Lean*: `exists_b_gt_of_isLeading` in `RSKStep/Lemmas/MW.lean`; the two
consequences are `isLeading_b_lt_ladderSeg_b` ($`I^{*}\cap I^{\natural}=\emptyset`,
stated as: a leading segment never attains the maximal begin
$`b(\Lambda_{\mathfrak{d}(i)})` of its depth fiber) and
`nondegenerate_of_minB_lt`.
:::

:::proof "prop_main2_1"
Take $`i\in I^{*}` violating the claim with $`b(\Delta_i)` minimal. If
$`i=i^{*}_{\min}`, every $`j` in its fiber has
$`b(\Delta_j)=\min\mathfrak{m}`; applying this to the special index of the
fiber contradicts $`\min\lambda(\mathfrak{m})>\min\mathfrak{m}`. Otherwise,
compare the fiber of $`i^{-}` with that of $`i` via {uses "lem_ib_1"}[] to
contradict minimality. Non-degeneracy: if $`b(\Delta_i)=e(\Delta_i)` for
$`i\in I^{*}`, any $`j` with $`b(\Delta_j)>b(\Delta_i)` satisfies
$`\Delta_i\ll\Delta_j`, so $`\mathfrak{d}(i)>\mathfrak{d}(j)` — contradiction.

*Lean*: the minimal counterexample is replaced by structural induction along
the leading chain (`induction hs` on `IsLeading`): the violation at
$`\Delta_{i_j}` is transferred to $`\Delta_{i_{j-1}}` via {uses "lem_ib_1"}[]
(`exists_ll_of_lt_depth`), and the base case uses that the last entry of
`fiberList` attains $`b(\Lambda_{\mathfrak{d}(i)})` (`ladderSeg_b`).
:::

:::proposition "prop_main2_2" (parent := "mw_core") (tags := "todo, target") (effort := "large") (priority := "high")
*Proposition 3.3(2)* (`lem: main2`, part `part: cm1`) — *the goal*.
Suppose $`\mathfrak{m}\ne 0` and
$`\min\mathfrak{m}<\min\lambda(\mathfrak{m})`. For $`i\in I^{*}`, let
$`i^{\#}` be as in {uses "sharp_index"}[]. Then
$$`I_{\sharp}=\{i^{\#} : i\in I^{*}\}\subset I'`
is a set of leading indices (in the sense of {uses "mw_leading"}[]) for the
derived multisegment $`\mathfrak{m}'` of {uses "k_step"}[]. In particular,
$$`\Delta^{\circ}(\mathfrak{m})=\Delta^{\circ}(\mathfrak{m}').`
:::

:::proof "prop_main2_2"
By {uses "prop_main2_1"}[], $`I_{\sharp}\cap I^{\natural}=\emptyset`, i.e.
$`I_{\sharp}\subset I'`. Fix $`i\in I^{*}`, let $`j=i^{\#}` and
$`k=j^{\vee}`; equation {uses "eq_derived_end"}[] gives
$`e(\Delta_j')=e(\Delta_k)\le e(\Delta_j)`, and the defining property of
$`i^{\#}` gives $`b(\Delta_i)=b(\Delta_j')=b(\Delta_j)<b(\Delta_k)`
(equation `eq: dist`). Three cases:

1. $`i=i^{*}_{\min}`: $`\Delta_j'` is the shortest segment of
   $`\mathfrak{m}'` beginning at $`\min\mathfrak{m}` — a shorter one would
   produce, via {uses "eq_derived_end"}[], a segment strictly between
   $`\Delta_{l^{\vee}}` and $`\Delta_l`, contradicting {uses "lem_id_1"}[].
2. $`i\ne i^{*}_{\max}`: with $`j'=(i^{+})^{\#}`, one shows
   $`\Delta_j'\ll\Delta_{j'}'` using {uses "lem_id_3"}[], and that no segment
   $`\Delta` of $`\mathfrak{m}'` satisfies $`\Delta_j'\ll\Delta`,
   $`b(\Delta)=b(\Delta_j')+1` and $`\Delta\subsetneq\Delta_{j'}'` — via
   {uses "lem_id_2"}[] (twice) and {uses "lem_ib_1"}[].
3. $`i=i^{*}_{\max}`: no segment $`\Delta` of $`\mathfrak{m}'` has
   $`\Delta_j'\ll\Delta` and $`b(\Delta)=b(\Delta_j')+1` — as in the previous
   case, using {uses "lem_id_2"}[] and {uses "lem_ib_1"}[].

Together these say exactly that $`\{i^{\#}: i\in I^{*}\}` is obtained by the
greedy selection of {uses "mw_leading"}[] applied to $`\mathfrak{m}'`, and
that the selection stops after $`|I^{*}|` steps, whence
$`\Delta^{\circ}(\mathfrak{m}')=[\min\mathfrak{m},\min\mathfrak{m}+|I^{*}|-1]
=\Delta^{\circ}(\mathfrak{m})`.
:::

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, H. Vincent Poor, Iickho Song,
   Wenyi Zhang, "A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent
   Fidelity Criteria", arXiv:2405.11818 (v1), https://arxiv.org/abs/2405.11818. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.BitMeasures
public import PaperLib.InformationTheory.RateDistortion.ChannelSimplex
public import PaperLib.InformationTheory.RateDistortion.EliasGamma
public import PaperLib.InformationTheory.RateDistortion.Markov
public import PaperLib.InformationTheory.RateDistortion.SideInfo

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup

/-!
# Definitions, Admissible Test Channels, and Rate-Distortion Functions (`arXiv:2405.11818v1`)

Core definitions and foundational characterizations from Sections II and IV-A of Jiakun Liu,
H. Vincent Poor, Iickho Song, and Wenyi Zhang, *"A Rate-Distortion Analysis for Composite Sources
Under Subsource-Dependent Fidelity Criteria"* (`arXiv:2405.11818v1`). The fidelity criteria,
code definitions, admissible reproduction predicate $\Xi(D)$, rate-distortion functions
$R^*(D), R^{\mathrm{C}}(D), R^{\mathrm{G}}(D)$, and Corollary 7 are formulated on general
measurable spaces $\mathcal{X}, \hat{\mathcal{X}}$ with finite state, criterion, and label
alphabets $\mathcal{S}, \Lambda, \mathcal{U}$; finite-alphabet test-channel bridges are provided
for the coding theorems and worked examples.

## Main declarations

- Subsource-dependent fidelity criteria (`\eqref{e:definitions.criteria.ssdependent}`):
  `MeetsFidelityCriterion`, `MeetsFidelityCriterionFn`, `subsourceCount`, `subsourceCountFn`,
  `meetsFidelityCriterion_ofFn`.
- Variable-length, lossless, classify-then-compress (CTC), and label-based codes
  (Definitions 1–4): `VariableLengthCode`, `IsLossless`, `subseqByLabel`, `IsCTCCode`,
  `LabelBasedCode`.
- Active criteria $\bar{\Lambda}$, shifted distortion $d_{\lambda,\delta}$
  (`\eqref{e:sketches.general.dismeas}`), admissible random variables $\Xi(D)$, and
  rate-distortion functions $R^*(D)$, $R^{\mathrm{C}}(D)$, $R^{\mathrm{G}}(D)$
  (`\eqref{e:results.rate}`–`\eqref{e:results.parate}`): `subsourceProb`, `activeCriteria`,
  `shiftedDistortion`, `subsourceIndicator`, `IsAdmissibleRV`, `optRD`, `ctcRD`, `labelRD`,
  together with finite-alphabet bridges `IsFeasibleChannel`, `optRD_toMeasure_eq_sideInfoRD`,
  `ctcRD_toMeasure_eq_sInf_channel`, `labelRD_toMeasure_eq_sInf_channel`.
- Equivalent characterization of $\Xi(D)$ (Corollary 7):
  `isAdmissibleRV_iff_shiftedDistortion`.
- Variable-length code construction from block codes (Lemma 1):
  `maxCodeLength`, `exists_variableLengthCode_of_blockCodes`.

## Source correspondence

- `\eqref{e:definitions.criteria.ssdependent}`:
  `MeetsFidelityCriterion`, `MeetsFidelityCriterionFn`, `meetsFidelityCriterion_ofFn`.
- `\label{def:definitions.codes.varlen}` (Definition 1): `VariableLengthCode`.
- `\label{def:definitions.codes.lossless}` (Definition 2): `IsLossless`, `isLossless_def`,
  `isLossless_iff`.
- `\label{def:definitions.codes.ctc}` (Definition 3): `subseqByLabel`, `IsCTCCode`,
  `isCTCCode_def`, `isCTCCode_iff`.
- `\label{def:definitions.codes.label}` (Definition 4): `LabelBasedCode`.
- `\label{u:definitions.rdfunctions}`, `\eqref{e:results.rate}`, `\eqref{e:results.ctcrate}`,
  `\eqref{e:results.parate}`: `subsourceProb`, `activeCriteria`, `IsAdmissibleRV`, `optRD`,
  `ctcRD`, `labelRD`, `optRD_eq_sInf_isAdmissibleRV`, `ctcRD_eq_sInf_isAdmissibleRV`,
  `labelRD_eq_sInf_isAdmissibleRV`.
- `\label{cor:sketches.general.rdfunction}` (Corollary 7, `\eqref{e:sketches.general.dismeas}`):
  `shiftedDistortion`, `isAdmissibleRV_iff_shiftedDistortion`.
- `\label{lem:sketches.general.vlcc}` (Lemma 1, `\eqref{e:sketches.general.rate}`):
  `maxCodeLength`, `exists_variableLengthCode_of_blockCodes`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section FidelityCriteria

variable {S X Xhat : Type*}

/-- Subsource-dependent fidelity criterion `(d, S_*, δ)` on finite sequences `s : List S`,
`x : List X`, and `xhat : List Xhat` (`\eqref{e:definitions.criteria.ssdependent}`):
$\sum_{i : s_i \in \mathcal{S}_*} (d(x_i, \hat{x}_i) - \delta) \le 0$. -/
def MeetsFidelityCriterion (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ)
    (s : List S) (x : List X) (xhat : List Xhat) : Prop := by
  classical
  exact (((s.zip (x.zip xhat)).filter (fun t ↦ decide (t.1 ∈ S_star))).map
    (fun t ↦ d t.2.1 t.2.2 - δ)).sum ≤ 0

/-- Subsource-dependent fidelity criterion `(d, S_*, δ)` on fixed-length `Fin n` tuples
(`\eqref{e:definitions.criteria.ssdependent}`). -/
def MeetsFidelityCriterionFn {n : ℕ} (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ)
    (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat) : Prop :=
  (∑ i : Fin n, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) ≤ 0

/-- Definitional unfolding of `MeetsFidelityCriterionFn`. -/
lemma meetsFidelityCriterionFn_def {n : ℕ} (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ)
    (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat) :
    MeetsFidelityCriterionFn d S_star δ s x xhat =
      ((∑ i : Fin n, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) ≤ 0) := rfl

/-- Number of positions in a state sequence `s : List S` belonging to `S_star`. -/
def subsourceCount (S_star : Set S) (s : List S) : ℕ := by
  classical
  exact (s.filter (fun si ↦ decide (si ∈ S_star))).length

/-- Number of positions in a `Fin n` state tuple `s : Fin n → S` belonging to `S_star`. -/
def subsourceCountFn {n : ℕ} (S_star : Set S) (s : Fin n → S) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i ↦ s i ∈ S_star)).card

/-- Real cast of `subsourceCountFn` as a sum of `Set.indicator` terms. -/
lemma natCast_subsourceCountFn {n : ℕ} (S_star : Set S) (s : Fin n → S) :
    (subsourceCountFn S_star s : ℝ) = ∑ i : Fin n, S_star.indicator (fun _ ↦ (1 : ℝ)) (s i) := by
  classical
  change ((Finset.univ.filter (fun i ↦ s i ∈ S_star)).card : ℝ) = _
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : s i ∈ S_star <;> simp [hi]

private lemma list_sum_filter_map_ofFn {n : ℕ} (p : Fin n → Bool) (f : Fin n → ℝ) :
    (((List.finRange n).filter p).map f).sum = ∑ i : Fin n, if p i then f i else 0 := by
  have h1 : ∀ l : List (Fin n),
      ((l.filter p).map f).sum = (l.map (fun i ↦ if p i then f i else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      by_cases hp : p a = true
      · simp [hp, ih]
      · simp [hp, ih]
  rw [h1, ← Fin.sum_univ_def]

private lemma zip_ofFn_triple {n : ℕ} (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat) :
    (List.ofFn s).zip ((List.ofFn x).zip (List.ofFn xhat)) =
      (List.finRange n).map (fun i ↦ (s i, x i, xhat i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

/-- Equivalence between `MeetsFidelityCriterion` on `List.ofFn` tuples and
`MeetsFidelityCriterionFn` on `Fin n` tuples. -/
theorem meetsFidelityCriterion_ofFn {n : ℕ} (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ)
    (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat) :
    MeetsFidelityCriterion d S_star δ (List.ofFn s) (List.ofFn x) (List.ofFn xhat) ↔
      MeetsFidelityCriterionFn d S_star δ s x xhat := by
  classical
  unfold MeetsFidelityCriterion
  rw [meetsFidelityCriterionFn_def, zip_ofFn_triple]
  have hfilt :
      (((List.finRange n).map (fun i ↦ (s i, x i, xhat i))).filter
        (fun t ↦ decide (t.1 ∈ S_star))).map (fun t ↦ d t.2.1 t.2.2 - δ) =
      ((List.finRange n).filter (fun i ↦ decide (s i ∈ S_star))).map
        (fun i ↦ d (x i) (xhat i) - δ) := by
    rw [List.filter_map, List.map_map]
    rfl
  rw [hfilt, list_sum_filter_map_ofFn]
  refine Iff.of_eq (congrArg (· ≤ 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
  by_cases hi : s i ∈ S_star <;> simp [hi]

/-- Equivalence between `MeetsFidelityCriterion` on equal-length lists and
`MeetsFidelityCriterionFn` on indexed tuples. -/
theorem meetsFidelityCriterion_iff_getElem {n : ℕ} (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ)
    {s : List S} {x : List X} {xhat : List Xhat}
    (hs : s.length = n) (hx : x.length = n) (hxhat : xhat.length = n) :
    MeetsFidelityCriterion d S_star δ s x xhat ↔
      MeetsFidelityCriterionFn d S_star δ
        (fun i : Fin n ↦ s[i.1]'(hs ▸ i.2))
        (fun i : Fin n ↦ x[i.1]'(hx ▸ i.2))
        (fun i : Fin n ↦ xhat[i.1]'(hxhat ▸ i.2)) := by
  have hs' : List.ofFn (fun i : Fin n ↦ s[i.1]'(hs ▸ i.2)) = s := by
    apply List.ext_getElem <;> simp [hs]
  have hx' : List.ofFn (fun i : Fin n ↦ x[i.1]'(hx ▸ i.2)) = x := by
    apply List.ext_getElem <;> simp [hx]
  have hxhat' : List.ofFn (fun i : Fin n ↦ xhat[i.1]'(hxhat ▸ i.2)) = xhat := by
    apply List.ext_getElem <;> simp [hxhat]
  have h := meetsFidelityCriterion_ofFn d S_star δ
    (fun i : Fin n ↦ s[i.1]'(hs ▸ i.2))
    (fun i : Fin n ↦ x[i.1]'(hx ▸ i.2))
    (fun i : Fin n ↦ xhat[i.1]'(hxhat ▸ i.2))
  rwa [hs', hx', hxhat'] at h

/-- `MeetsFidelityCriterionFn` at level `δ + ε` rewritten via `subsourceCountFn`. -/
theorem meetsFidelityCriterionFn_add_iff {n : ℕ} (d : X → Xhat → ℝ) (S_star : Set S)
    (δ ε : ℝ) (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat) :
    MeetsFidelityCriterionFn d S_star (δ + ε) s x xhat ↔
      (∑ i : Fin n, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) ≤
        (subsourceCountFn S_star s : ℝ) * ε := by
  classical
  rw [meetsFidelityCriterionFn_def, natCast_subsourceCountFn, Finset.sum_mul]
  have hsum :
      (∑ i : Fin n, S_star.indicator (fun _ ↦ d (x i) (xhat i) - (δ + ε)) (s i)) =
        (∑ i : Fin n, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) -
          ∑ i : Fin n, S_star.indicator (fun _ ↦ (1 : ℝ)) (s i) * ε := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : s i ∈ S_star <;> simp [hi]
    ring
  rw [hsum, sub_le_iff_le_add, zero_add]

/-- Every sequence meets `(d, S_*, δ)` when `S_star` is disjoint from the states in `s`. -/
theorem meetsFidelityCriterionFn_of_forall_notMem {n : ℕ} (d : X → Xhat → ℝ) (S_star : Set S)
    (δ : ℝ) {s : Fin n → S} (hs : ∀ i : Fin n, s i ∉ S_star)
    (x : Fin n → X) (xhat : Fin n → Xhat) :
    MeetsFidelityCriterionFn d S_star δ s x xhat := by
  rw [meetsFidelityCriterionFn_def]
  have hzero : (∑ i : Fin n, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hs i) _
  rw [hzero]

end FidelityCriteria

section Codes

variable {X Xhat U : Type*}

/-- **Definition 1**: an `(X, Xhat)`-variable-length code
is a pair `(encode, decode)` of maps `X* → {0, 1}*` and `{0, 1}* → Xhat*` preserving sequence
length on every encoded input: `|decode (encode x)| = |x|`. -/
@[ext]
structure VariableLengthCode (X Xhat : Type*) where
  /-- Encoder mapping finite source sequences to binary codewords. -/
  encode : List X → List Bool
  /-- Decoder mapping binary codewords to finite reproduction sequences. -/
  decode : List Bool → List Xhat
  /-- Reproduction sequences have the same length as source sequences. -/
  length_eq : ∀ xs : List X, (decode (encode xs)).length = xs.length

/-- **Definition 2**: an `(X, X)`-variable-length code
is `X`-lossless if `decode (encode x) = x` for all `x ∈ X*`. -/
def IsLossless (c : VariableLengthCode X X) : Prop :=
  ∀ xs : List X, c.decode (c.encode xs) = xs

/-- Definitional unfolding of `IsLossless`. -/
lemma isLossless_def (c : VariableLengthCode X X) :
    IsLossless c = (∀ xs : List X, c.decode (c.encode xs) = xs) := rfl

/-- Characterization of `IsLossless`. -/
@[simp, grind =]
theorem isLossless_iff {c : VariableLengthCode X X} :
    IsLossless c ↔ ∀ xs : List X, c.decode (c.encode xs) = xs := Iff.rfl

/-- Subsequence `x_{J(u)}` of `xs` at positions where the aligned label sequence `us` equals `u`. -/
def subseqByLabel {α : Type*} (xs : List α) (us : List U) (u : U) : List α := by
  classical
  exact ((xs.zip us).filter (fun p ↦ decide (p.2 = u))).map Prod.fst

/-- Empty-list simplification for `subseqByLabel`. -/
@[simp]
lemma subseqByLabel_nil {α : Type*} (u : U) :
    subseqByLabel ([] : List α) ([] : List U) u = [] := by
  classical
  rfl

/-- Cons simplification for `subseqByLabel` when the head label equals `u`. -/
@[simp]
lemma subseqByLabel_cons_of_eq {α : Type*} (x : α) (xs : List α) {u' u : U} (us : List U)
    (h : u' = u) :
    subseqByLabel (x :: xs) (u' :: us) u = x :: subseqByLabel xs us u := by
  classical
  unfold subseqByLabel
  simp [h]

/-- Cons simplification for `subseqByLabel` when the head label differs from `u`. -/
@[simp]
lemma subseqByLabel_cons_of_ne {α : Type*} (x : α) (xs : List α) {u' u : U} (us : List U)
    (h : u' ≠ u) :
    subseqByLabel (x :: xs) (u' :: us) u = subseqByLabel xs us u := by
  classical
  unfold subseqByLabel
  simp [h]

/-- Length of `subseqByLabel xs us u` never exceeds `xs.length`. -/
lemma subseqByLabel_length_le {α : Type*} (xs : List α) (us : List U) (u : U) :
    (subseqByLabel xs us u).length ≤ xs.length := by
  classical
  unfold subseqByLabel
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Sum of `subseqByLabel` lengths across all labels `u : U` equals `xs.length` when
`xs.length = us.length`. -/
lemma sum_subseqByLabel_length {α : Type*} [Fintype U] (xs : List α) (us : List U)
    (hlen : xs.length = us.length) :
    (∑ u : U, (subseqByLabel xs us u).length) = xs.length := by
  classical
  induction xs generalizing us with
  | nil =>
    cases us with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases us with
    | nil => simp at hlen
    | cons u' us =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hterm : ∀ u : U,
          (subseqByLabel (x :: xs) (u' :: us) u).length =
            (if u' = u then 1 else 0) + (subseqByLabel xs us u).length := by
        intro u
        by_cases hu : u' = u
        · rw [subseqByLabel_cons_of_eq x xs us hu,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hu), List.length_cons]
          omega
        · rw [subseqByLabel_cons_of_ne x xs us hu, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h),
            zero_add]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ih us hlen]
      simp [Nat.add_comm]

/-- **Definition 3**: an `(X, Xhat, U, cls)`-CTC code is
an `(X, Xhat)`-variable-length code `(encode, decode)` admitting a label decoder
`ψ : {0, 1}* → U*` and per-class codec `g : X* × U → Xhat*` such that `ψ (encode x) = cls(x)`
and `decode (encode x)_{J(u)} = g (x_{J(u)}, u)` for all `x ∈ X*` and `u ∈ U`. -/
def IsCTCCode (cls : X → U) (c : VariableLengthCode X Xhat) : Prop :=
  ∃ (ψ : List Bool → List U) (g : List X → U → List Xhat),
    (∀ xs : List X, ψ (c.encode xs) = xs.map cls) ∧
    (∀ (xs : List X) (u : U),
      subseqByLabel (c.decode (c.encode xs)) (xs.map cls) u =
        g (subseqByLabel xs (xs.map cls) u) u)

/-- Definitional unfolding of `IsCTCCode`. -/
lemma isCTCCode_def (cls : X → U) (c : VariableLengthCode X Xhat) :
    IsCTCCode cls c =
      (∃ (ψ : List Bool → List U) (g : List X → U → List Xhat),
        (∀ xs : List X, ψ (c.encode xs) = xs.map cls) ∧
        (∀ (xs : List X) (u : U),
          subseqByLabel (c.decode (c.encode xs)) (xs.map cls) u =
            g (subseqByLabel xs (xs.map cls) u) u)) := rfl

/-- Characterization of `IsCTCCode`. -/
@[simp, grind =]
theorem isCTCCode_iff {cls : X → U} {c : VariableLengthCode X Xhat} :
    IsCTCCode cls c ↔
      ∃ (ψ : List Bool → List U) (g : List X → U → List Xhat),
        (∀ xs : List X, ψ (c.encode xs) = xs.map cls) ∧
        (∀ (xs : List X) (u : U),
          subseqByLabel (c.decode (c.encode xs)) (xs.map cls) u =
            g (subseqByLabel xs (xs.map cls) u) u) := Iff.rfl

/-- **Definition 4**: an `(X, Xhat, U)`-label-based code
is a pair `(encode, decode)` of maps `(X × U)* → {0, 1}*` and `{0, 1}* × U* → Xhat*` satisfying
`|decode (encode (x, u), u)| = n` for all `n ≥ 0`, `x ∈ X^n`, and `u ∈ U^n`. -/
@[ext]
structure LabelBasedCode (X Xhat U : Type*) where
  /-- Encoder mapping aligned symbol-label sequences to binary codewords. -/
  encode : List (X × U) → List Bool
  /-- Decoder mapping binary codewords and side-information labels to reproduction sequences. -/
  decode : List Bool → List U → List Xhat
  /-- Reproduction sequences have the same length as input symbol-label sequences. -/
  length_eq : ∀ xus : List (X × U), (decode (encode xus) (xus.map Prod.snd)).length = xus.length

/-- Encode separate equal-length symbol and label sequences `xs : List X`, `us : List U`. -/
def LabelBasedCode.encodePair (c : LabelBasedCode X Xhat U) (xs : List X) (us : List U) :
    List Bool :=
  c.encode (xs.zip us)

/-- Definitional unfolding of `LabelBasedCode.encodePair`. -/
lemma LabelBasedCode.encodePair_def (c : LabelBasedCode X Xhat U) (xs : List X) (us : List U) :
    c.encodePair xs us = c.encode (xs.zip us) := rfl

/-- Length preservation of `LabelBasedCode` for equal-length `xs` and `us`. -/
theorem LabelBasedCode.decode_encodePair_length (c : LabelBasedCode X Xhat U)
    {xs : List X} {us : List U} (hlen : xs.length = us.length) :
    (c.decode (c.encodePair xs us) us).length = xs.length := by
  have hmap : (xs.zip us).map Prod.snd = us := List.map_snd_zip (le_of_eq hlen.symm)
  have hlen_zip : (xs.zip us).length = xs.length := by simp [hlen]
  have h := c.length_eq (xs.zip us)
  rwa [← LabelBasedCode.encodePair_def, hmap, hlen_zip] at h

end Codes

section RDFunctions

variable {S X Xhat U Λ : Type*}

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    (∑ a : α, (p a).toReal) = 1 := by
  have htsum : (∑ a : α, p a) = 1 := by simpa using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), htsum, ENNReal.toReal_one]

private lemma measurable_of_finite_domain {α β : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) :
    Measurable f :=
  fun s _ ↦ (s.preimage f).toFinite.measurableSet

/-- Probability $\Pr[S \in A]$ under a composite-source joint law `μ : Measure (S × X)`. -/
def subsourceProb [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (A : Set S) : ℝ :=
  μ.real (Prod.fst ⁻¹' A)

/-- Definitional unfolding of `subsourceProb`. -/
lemma subsourceProb_def [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (A : Set S) :
    subsourceProb μ A = μ.real (Prod.fst ⁻¹' A) := rfl

/-- `subsourceProb μ A` is non-negative. -/
theorem subsourceProb_nonneg [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (A : Set S) :
    0 ≤ subsourceProb μ A :=
  measureReal_nonneg

/-- `subsourceProb μ A` is at most `1` for any probability measure `μ`. -/
theorem subsourceProb_le_one [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] (A : Set S) :
    subsourceProb μ A ≤ 1 := by
  rw [subsourceProb_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- `subsourceProb μ Set.univ = 1` for any probability measure `μ`. -/
@[simp]
theorem subsourceProb_univ [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] :
    subsourceProb μ Set.univ = 1 := by
  simp [subsourceProb_def]

/-- `0 < subsourceProb μ A` iff `μ (Prod.fst ⁻¹' A) ≠ 0` for any finite measure `μ`. -/
theorem subsourceProb_pos_iff [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (A : Set S) :
    0 < subsourceProb μ A ↔ μ (Prod.fst ⁻¹' A) ≠ 0 := by
  rw [subsourceProb_def, Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨fun ⟨hpos, _⟩ ↦ hpos.ne', fun hne ↦ ⟨pos_iff_ne_zero.mpr hne, measure_lt_top μ _⟩⟩

/-- `subsourceProb μ A = 0` iff `μ (Prod.fst ⁻¹' A) = 0` for any finite measure `μ`. -/
theorem subsourceProb_eq_zero_iff [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (A : Set S) :
    subsourceProb μ A = 0 ↔ μ (Prod.fst ⁻¹' A) = 0 := by
  rw [subsourceProb_def, Measure.real, ENNReal.toReal_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (measure_ne_top μ _), fun h ↦ Or.inl h⟩

/-- Finite-alphabet evaluation of `subsourceProb` on `pSX.toMeasure`. -/
theorem subsourceProb_toMeasure [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (A : Set S) :
    subsourceProb pSX.toMeasure A = ∑ p : S × X, A.indicator (fun _ ↦ (pSX p).toReal) p.1 := by
  classical
  rw [subsourceProb_def, Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun p _ ↦ by
      by_cases hp : p ∈ Prod.fst ⁻¹' A
      · rw [Set.indicator_of_mem hp]; exact pSX.apply_ne_top p
      · rw [Set.indicator_of_notMem hp]; exact ENNReal.zero_ne_top)]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p.1 ∈ A <;> simp [hp]

/-- Finite-alphabet vanishing characterization of `subsourceProb pSX.toMeasure A`. -/
theorem subsourceProb_toMeasure_eq_zero_iff [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace X]
    (pSX : PMF (S × X)) (A : Set S) :
    subsourceProb pSX.toMeasure A = 0 ↔ ∀ s ∈ A, ∀ x : X, pSX (s, x) = 0 := by
  have hmeas : MeasurableSet (Prod.fst ⁻¹' A : Set (S × X)) :=
    measurable_fst A.toFinite.measurableSet
  rw [subsourceProb_eq_zero_iff, PMF.toMeasure_apply_eq_zero_iff _ hmeas, Set.disjoint_left]
  simp only [PMF.mem_support_iff, Set.mem_preimage, Prod.forall]
  exact ⟨fun h s hs x ↦ by_contra fun hne ↦ h s x hne hs, fun h s x hne hs ↦ hne (h s hs x)⟩

/-- Finite-alphabet positivity characterization of `subsourceProb pSX.toMeasure A`. -/
theorem subsourceProb_toMeasure_pos_iff [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace X]
    (pSX : PMF (S × X)) (A : Set S) :
    0 < subsourceProb pSX.toMeasure A ↔ ∃ s ∈ A, ∃ x : X, pSX (s, x) ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (subsourceProb_nonneg _ _), ne_comm,
    ne_eq, subsourceProb_toMeasure_eq_zero_iff]
  push Not
  rfl

/-- Active criteria index set
$\bar{\Lambda} = \{\lambda \in \Lambda \mid \Pr[S \in \mathcal{S}_\lambda] > 0\}$
(Section II-C). -/
def activeCriteria [MeasurableSpace S] [MeasurableSpace X] [Fintype Λ]
    (μ : Measure (S × X)) (S_sub : Λ → Set S) : Finset Λ :=
  Finset.univ.filter (fun l ↦ 0 < subsourceProb μ (S_sub l))

/-- Definitional unfolding of `activeCriteria`. -/
lemma activeCriteria_def [MeasurableSpace S] [MeasurableSpace X] [Fintype Λ]
    (μ : Measure (S × X)) (S_sub : Λ → Set S) :
    activeCriteria μ S_sub =
      Finset.univ.filter (fun l ↦ 0 < subsourceProb μ (S_sub l)) := rfl

/-- Membership characterization for `activeCriteria`. -/
@[simp, grind =]
theorem mem_activeCriteria_iff [MeasurableSpace S] [MeasurableSpace X] [Fintype Λ]
    (μ : Measure (S × X)) (S_sub : Λ → Set S) (l : Λ) :
    l ∈ activeCriteria μ S_sub ↔ 0 < subsourceProb μ (S_sub l) := by
  simp [activeCriteria_def]

/-- Shifted side-information distortion measure $d_{\lambda,\delta}(x, \hat{x}, s)$
(`\eqref{e:sketches.general.dismeas}`), taking value $d_\lambda(x, \hat{x})$ when
$s \in \mathcal{S}_\lambda$ and $\delta$ otherwise (with argument order `(s, x, xhat)` matching
`sideInfoDistortion`). -/
def shiftedDistortion (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (l : Λ) (s : S) (x : X) (xhat : Xhat) : ℝ := by
  classical
  exact if s ∈ S_sub l then d l x xhat else D l

/-- Evaluation of `shiftedDistortion` when `s ∈ S_sub l`. -/
@[simp]
lemma shiftedDistortion_of_mem (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (l : Λ) {s : S} (hs : s ∈ S_sub l) (x : X) (xhat : Xhat) :
    shiftedDistortion d S_sub D l s x xhat = d l x xhat := by
  classical
  unfold shiftedDistortion
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)

/-- Evaluation of `shiftedDistortion` when `s ∉ S_sub l`. -/
@[simp]
lemma shiftedDistortion_of_notMem (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (l : Λ) {s : S} (hs : s ∉ S_sub l) (x : X) (xhat : Xhat) :
    shiftedDistortion d S_sub D l s x xhat = D l := by
  classical
  unfold shiftedDistortion
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)

/-- Subsource indicator $\chi_\lambda(s) \in \{0, 1\}$ (`\eqref{e:allocation.indicator}`). -/
def subsourceIndicator (S_sub : Λ → Set S) (l : Λ) (s : S) : ℝ :=
  (S_sub l).indicator (fun _ ↦ 1) s

/-- Definitional unfolding of `subsourceIndicator`. -/
lemma subsourceIndicator_def (S_sub : Λ → Set S) (l : Λ) (s : S) :
    subsourceIndicator S_sub l s = (S_sub l).indicator (fun _ ↦ 1) s := rfl

/-- Evaluation of `subsourceIndicator` when `s ∈ S_sub l`. -/
@[simp]
lemma subsourceIndicator_of_mem (S_sub : Λ → Set S) (l : Λ) {s : S} (hs : s ∈ S_sub l) :
    subsourceIndicator S_sub l s = 1 :=
  Set.indicator_of_mem hs _

/-- Evaluation of `subsourceIndicator` when `s ∉ S_sub l`. -/
@[simp]
lemma subsourceIndicator_of_notMem (S_sub : Λ → Set S) (l : Λ) {s : S} (hs : s ∉ S_sub l) :
    subsourceIndicator S_sub l s = 0 :=
  Set.indicator_of_notMem hs _

/-- Admissible reproduction random variable predicate $\hat{X} \in \Xi(D)$
(Section II-C) on general measurable spaces `X`, `Xhat`:
$(S, X)$ has joint distribution `μ`, $S \leftrightarrow X \leftrightarrow \hat{X}$ forms a Markov
chain, and for every active criterion $\lambda \in \bar{\Lambda}$, the conditional law of
$(X, \hat{X})$ given $S \in \mathcal{S}_\lambda$ makes $d_\lambda$ integrable with
$E[d_\lambda(X, \hat{X}) \mid S \in \mathcal{S}_\lambda] \le D(\lambda)$. -/
def IsAdmissibleRV {Ω : Type*} [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (S_rv : Ω → S) (X_rv : Ω → X) (Xhat_rv : Ω → Xhat) (P : Measure Ω) : Prop :=
  Measurable S_rv ∧ Measurable X_rv ∧ Measurable Xhat_rv ∧
  P.map (fun ω ↦ (S_rv ω, X_rv ω)) = μ ∧
  SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
    (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P ∧
  ∀ l ∈ activeCriteria μ S_sub,
    Integrable (Function.uncurry (d l))
      ((P[|S_rv ⁻¹' S_sub l]).map (fun ω ↦ (X_rv ω, Xhat_rv ω))) ∧
    (∫ ω, d l (X_rv ω) (Xhat_rv ω) ∂(P[|S_rv ⁻¹' S_sub l])) ≤ D l

/-- Definitional unfolding of `IsAdmissibleRV`. -/
lemma isAdmissibleRV_def {Ω : Type*} [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (S_rv : Ω → S) (X_rv : Ω → X) (Xhat_rv : Ω → Xhat) (P : Measure Ω) :
    IsAdmissibleRV μ d S_sub D S_rv X_rv Xhat_rv P =
      (Measurable S_rv ∧ Measurable X_rv ∧ Measurable Xhat_rv ∧
      P.map (fun ω ↦ (S_rv ω, X_rv ω)) = μ ∧
      SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
        (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P ∧
      ∀ l ∈ activeCriteria μ S_sub,
        Integrable (Function.uncurry (d l))
          ((P[|S_rv ⁻¹' S_sub l]).map (fun ω ↦ (X_rv ω, Xhat_rv ω))) ∧
        (∫ ω, d l (X_rv ω) (Xhat_rv ω) ∂(P[|S_rv ⁻¹' S_sub l])) ≤ D l) := rfl

/-- Characterization of `IsAdmissibleRV`. -/
@[simp, grind =]
theorem isAdmissibleRV_iff {Ω : Type*} [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (S_rv : Ω → S) (X_rv : Ω → X) (Xhat_rv : Ω → Xhat) (P : Measure Ω) :
    IsAdmissibleRV μ d S_sub D S_rv X_rv Xhat_rv P ↔
      Measurable S_rv ∧ Measurable X_rv ∧ Measurable Xhat_rv ∧
      P.map (fun ω ↦ (S_rv ω, X_rv ω)) = μ ∧
      SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
        (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P ∧
      ∀ l ∈ activeCriteria μ S_sub,
        Integrable (Function.uncurry (d l))
          ((P[|S_rv ⁻¹' S_sub l]).map (fun ω ↦ (X_rv ω, Xhat_rv ω))) ∧
        (∫ ω, d l (X_rv ω) (Xhat_rv ω) ∂(P[|S_rv ⁻¹' S_sub l])) ≤ D l := Iff.rfl

/-- Optimal variable-length rate-distortion function
$R^*(D) = \inf_{\hat{X} \in \Xi(D)} I(X; \hat{X})$ (`\eqref{e:results.rate}`) on general
measurable spaces `X`, `Xhat`. -/
def optRD [Fintype Λ] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
    IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
    r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) ν}

/-- Definitional unfolding of `optRD`. -/
lemma optRD_def [Fintype Λ] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ) :
    optRD μ d S_sub D =
      sInf {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
        r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) ν} := rfl

/-- CTC rate-distortion function $R^{\mathrm{C}}(D) = \inf_{\hat{X} \in \Xi(D)} I(X; \hat{X}, c(X))$
(`\eqref{e:results.ctcrate}`) on general measurable spaces `X`, `Xhat`. -/
def ctcRD [Fintype Λ] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    (cls : X → U) (D : Λ → ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
    IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
    r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ (t.2.2, cls t.2.1)) ν}

/-- Definitional unfolding of `ctcRD`. -/
lemma ctcRD_def [Fintype Λ] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    (cls : X → U) (D : Λ → ℝ) :
    ctcRD μ d S_sub cls D =
      sInf {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
        r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ (t.2.2, cls t.2.1)) ν} := rfl

/-- Label-based rate-distortion function
$R^{\mathrm{G}}(D) = \inf_{\hat{X} \in \Xi(D)} I(X; \hat{X} \mid c(X))$
(`\eqref{e:results.parate}`) on general measurable spaces `X`, `Xhat`. -/
def labelRD [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    (cls : X → U) (D : Λ → ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
    IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
    r = bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
      (fun t ↦ t.2.2) (fun t ↦ cls t.2.1) ν}

/-- Definitional unfolding of `labelRD`. -/
lemma labelRD_def [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    (cls : X → U) (D : Λ → ℝ) :
    labelRD μ d S_sub cls D =
      sInf {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
        r = bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
          (fun t ↦ t.2.2) (fun t ↦ cls t.2.1) ν} := rfl

private lemma cond_map_triple_map_snd {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    {P : Measure Ω} {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat}
    (hS : Measurable S_rv) (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv)
    {E : Set S} (hE : MeasurableSet E) :
    ((P.map (fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω)))[|Prod.fst ⁻¹' E]).map Prod.snd =
      (P[|S_rv ⁻¹' E]).map (fun ω ↦ (X_rv ω, Xhat_rv ω)) := by
  let φ : Ω → S × X × Xhat := fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω)
  have hφ : Measurable φ := hS.prodMk (hX.prodMk hXhat)
  have hXXhat : Measurable (fun ω ↦ (X_rv ω, Xhat_rv ω)) := hX.prodMk hXhat
  ext A hA
  rw [Measure.map_apply measurable_snd hA, Measure.map_apply hXXhat hA,
    cond_apply (measurable_fst hE), cond_apply (hS hE),
    Measure.map_apply hφ (measurable_fst hE),
    Measure.map_apply hφ ((measurable_fst hE).inter (measurable_snd hA))]
  rfl

/-- Pushing forward an admissible random triple `(S_rv, X_rv, Xhat_rv)` to `S × X × Xhat`
preserves `IsAdmissibleRV`. -/
theorem isAdmissibleRV_map_triple {Ω : Type*} [Finite S] [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    {μ : Measure (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S} {D : Λ → ℝ}
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hadm : IsAdmissibleRV μ d S_sub D S_rv X_rv Xhat_rv P) :
    IsAdmissibleRV μ d S_sub D (fun t : S × X × Xhat ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2)
      (P.map (fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω))) := by
  obtain ⟨hS, hX, hXhat, hmarg, hCI, hact⟩ := hadm
  let φ : Ω → S × X × Xhat := fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω)
  have hφ : Measurable φ := hS.prodMk (hX.prodMk hXhat)
  have hX' : Measurable (fun t : S × X × Xhat ↦ t.2.1) := measurable_fst.comp measurable_snd
  have hXhat' : Measurable (fun t : S × X × Xhat ↦ t.2.2) := measurable_snd.comp measurable_snd
  refine ⟨measurable_fst, hX', hXhat', ?_, ?_, fun l hl ↦ ?_⟩
  · rw [Measure.map_map (measurable_fst.prodMk hX') hφ]
    exact hmarg
  · exact (subsigmaCondIndep_map_triple_iff hS hX hXhat).mp hCI
  · obtain ⟨hint, hle⟩ := hact l hl
    have hE : MeasurableSet (S_sub l) := (S_sub l).toFinite.measurableSet
    have hcond_map := cond_map_triple_map_snd (P := P) hS hX hXhat hE
    refine ⟨by rwa [hcond_map], ?_⟩
    have hint' : Integrable (Function.uncurry (d l))
        (((P.map φ)[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by rwa [hcond_map]
    have h1 : (∫ t, d l t.2.1 t.2.2 ∂((P.map φ)[|Prod.fst ⁻¹' S_sub l])) =
        ∫ p, Function.uncurry (d l) p ∂(((P.map φ)[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable hint'.aestronglyMeasurable).symm
    have h2 : (∫ ω, d l (X_rv ω) (Xhat_rv ω) ∂(P[|S_rv ⁻¹' S_sub l])) =
        ∫ p, Function.uncurry (d l) p ∂((P[|S_rv ⁻¹' S_sub l]).map (fun ω ↦ (X_rv ω, Xhat_rv ω))) :=
      (integral_map (hX.prodMk hXhat).aemeasurable hint.aestronglyMeasurable).symm
    rw [h1, hcond_map, ← h2]
    exact hle

private lemma measurable_triple_of_isAdmissibleRV {Ω : Type*} [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    {μ : Measure (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S} {D : Λ → ℝ}
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω}
    (hadm : IsAdmissibleRV μ d S_sub D S_rv X_rv Xhat_rv P) :
    Measurable (fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω)) :=
  hadm.1.prodMk (hadm.2.1.prodMk hadm.2.2.1)

private lemma isProbabilityMeasure_map_triple {Ω : Type*} [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    {μ : Measure (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S} {D : Λ → ℝ}
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω}
    [IsProbabilityMeasure P] (hadm : IsAdmissibleRV μ d S_sub D S_rv X_rv Xhat_rv P) :
    IsProbabilityMeasure (P.map (fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω))) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_triple_of_isAdmissibleRV hadm).aemeasurable).mpr inferInstance

/-- Lower bound $R^*(D) \le I(X; \hat{X})$ for every $\hat{X} \in \Xi(D)$ on general measurable
spaces `X`, `Xhat`. -/
theorem optRD_le_of_isAdmissibleRV {Ω : Type*} [Finite S] [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    {μ : Measure (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S} {D : Λ → ℝ}
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hadm : IsAdmissibleRV μ d S_sub D S_rv X_rv Xhat_rv P) :
    optRD μ d S_sub D ≤ bitMutualInfoRV X_rv Xhat_rv P := by
  have hφ := measurable_triple_of_isAdmissibleRV hadm
  rw [optRD_def]
  refine sInf_le
    ⟨P.map _, isProbabilityMeasure_map_triple hadm, isAdmissibleRV_map_triple hadm, ?_⟩
  rw [bitMutualInfoRV_def, bitMutualInfoRV_def,
    show (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = Prod.snd from rfl,
    Measure.map_map measurable_snd hφ]
  rfl

/-- Lower bound $R^{\mathrm{C}}(D) \le I(X; \hat{X}, c(X))$ for every $\hat{X} \in \Xi(D)$ on
general measurable spaces `X`, `Xhat`. -/
theorem ctcRD_le_of_isAdmissibleRV {Ω : Type*} [Finite S] [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat] [MeasurableSpace U]
    {μ : Measure (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S}
    {cls : X → U} (hcls : Measurable cls) {D : Λ → ℝ}
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hadm : IsAdmissibleRV μ d S_sub D S_rv X_rv Xhat_rv P) :
    ctcRD μ d S_sub cls D ≤
      bitMutualInfoRV X_rv (fun ω ↦ (Xhat_rv ω, cls (X_rv ω))) P := by
  have hφ := measurable_triple_of_isAdmissibleRV hadm
  rw [ctcRD_def]
  refine sInf_le
    ⟨P.map _, isProbabilityMeasure_map_triple hadm, isAdmissibleRV_map_triple hadm, ?_⟩
  have hg : Measurable (fun t : S × X × Xhat ↦ (t.2.1, (t.2.2, cls t.2.1))) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (hcls.comp (measurable_fst.comp measurable_snd)))
  rw [bitMutualInfoRV_def, bitMutualInfoRV_def, Measure.map_map hg hφ]
  rfl

/-- Lower bound $R^{\mathrm{G}}(D) \le I(X; \hat{X} \mid c(X))$ for every $\hat{X} \in \Xi(D)$ on
general measurable spaces `X`, `Xhat`. -/
theorem labelRD_le_of_isAdmissibleRV {Ω : Type*} [Finite S] [Fintype U] [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {μ : Measure (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S}
    {cls : X → U} (hcls : Measurable cls) {D : Λ → ℝ}
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hadm : IsAdmissibleRV μ d S_sub D S_rv X_rv Xhat_rv P) :
    labelRD μ d S_sub cls D ≤
      bitCondMutualInfoRV X_rv Xhat_rv (fun ω ↦ cls (X_rv ω)) P := by
  have hφ := measurable_triple_of_isAdmissibleRV hadm
  rw [labelRD_def]
  refine sInf_le
    ⟨P.map _, isProbabilityMeasure_map_triple hadm, isAdmissibleRV_map_triple hadm, ?_⟩
  rw [bitCondMutualInfoRV_def, bitCondMutualInfoRV_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hEu : MeasurableSet ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) :=
    (hcls.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton u)
  have hEu_ω : MeasurableSet ((fun ω ↦ cls (X_rv ω)) ⁻¹' {u}) :=
    (hcls.comp hadm.2.1) (measurableSet_singleton u)
  have hmass : (P.map (fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω)))
      ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) =
      P ((fun ω ↦ cls (X_rv ω)) ⁻¹' {u}) := Measure.map_apply hφ hEu
  rw [hmass]
  congr 1
  rw [bitMutualInfoRV_def, bitMutualInfoRV_def]
  congr 1
  have hpair_t : Measurable (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) := measurable_snd
  have hpair_ω : Measurable (fun ω ↦ (X_rv ω, Xhat_rv ω)) := hadm.2.1.prodMk hadm.2.2.1
  ext A hA
  rw [Measure.map_apply hpair_ω hA, Measure.map_apply hpair_t hA,
    cond_apply hEu_ω, cond_apply hEu, hmass, Measure.map_apply hφ (hEu.inter (hpair_t hA))]
  rfl

/-- Characterization of $R^*(D)$ (`\eqref{e:results.rate}`) as the infimum of $I(X; \hat{X})$
over all admissible random variables $\hat{X} \in \Xi(D)$. -/
theorem optRD_eq_sInf_isAdmissibleRV [Finite S] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ) :
    optRD μ d S_sub D =
      sInf {r : ℝ≥0∞ | ∃ (P : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure P)
        (Xhat_rv : S × X × Xhat → Xhat),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) Xhat_rv P ∧
        r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) Xhat_rv P} := by
  refine le_antisymm (le_sInf fun _ ⟨_, _, _, hadm, hr⟩ ↦ hr ▸ optRD_le_of_isAdmissibleRV hadm) ?_
  rw [optRD_def]
  exact le_sInf fun _ ⟨ν, hν, hadm, hr⟩ ↦ hr ▸ sInf_le ⟨ν, hν, fun t ↦ t.2.2, hadm, rfl⟩

/-- Characterization of $R^{\mathrm{C}}(D)$ (`\eqref{e:results.ctcrate}`) as the infimum of
$I(X; \hat{X}, c(X))$ over all admissible random variables $\hat{X} \in \Xi(D)$. -/
theorem ctcRD_eq_sInf_isAdmissibleRV [Finite S] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat] [MeasurableSpace U]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D : Λ → ℝ) :
    ctcRD μ d S_sub cls D =
      sInf {r : ℝ≥0∞ | ∃ (P : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure P)
        (Xhat_rv : S × X × Xhat → Xhat),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) Xhat_rv P ∧
        r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
          (fun t ↦ (Xhat_rv t, cls t.2.1)) P} := by
  refine le_antisymm
    (le_sInf fun _ ⟨_, _, _, hadm, hr⟩ ↦ hr ▸ ctcRD_le_of_isAdmissibleRV hcls hadm) ?_
  rw [ctcRD_def]
  exact le_sInf fun _ ⟨ν, hν, hadm, hr⟩ ↦ hr ▸ sInf_le ⟨ν, hν, fun t ↦ t.2.2, hadm, rfl⟩

/-- Characterization of $R^{\mathrm{G}}(D)$ (`\eqref{e:results.parate}`) as the infimum of
$I(X; \hat{X} \mid c(X))$ over all admissible random variables $\hat{X} \in \Xi(D)$. -/
theorem labelRD_eq_sInf_isAdmissibleRV [Finite S] [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D : Λ → ℝ) :
    labelRD μ d S_sub cls D =
      sInf {r : ℝ≥0∞ | ∃ (P : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure P)
        (Xhat_rv : S × X × Xhat → Xhat),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) Xhat_rv P ∧
        r = bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
          Xhat_rv (fun t ↦ cls t.2.1) P} := by
  refine le_antisymm
    (le_sInf fun _ ⟨_, _, _, hadm, hr⟩ ↦ hr ▸ labelRD_le_of_isAdmissibleRV hcls hadm) ?_
  rw [labelRD_def]
  exact le_sInf fun _ ⟨ν, hν, hadm, hr⟩ ↦ hr ▸ sInf_le ⟨ν, hν, fun t ↦ t.2.2, hadm, rfl⟩

private lemma shiftedDistortion_integral_decomp {Ω : Type*} [Finite S]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : Measurable S_rv) (hX : Measurable X_rv)
    (hmarg : P.map (fun ω ↦ (S_rv ω, X_rv ω)) = μ) (l : Λ)
    (hint : Integrable (fun ω ↦ shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω)) P) :
    P.real (S_rv ⁻¹' S_sub l) = subsourceProb μ (S_sub l) ∧
    (∫ ω, shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω) ∂P) =
      (∫ ω in S_rv ⁻¹' S_sub l, d l (X_rv ω) (Xhat_rv ω) ∂P) +
        (1 - subsourceProb μ (S_sub l)) * D l := by
  have hmeasS : MeasurableSet (S_rv ⁻¹' S_sub l) := hS (S_sub l).toFinite.measurableSet
  have hprob : P.real (S_rv ⁻¹' S_sub l) = subsourceProb μ (S_sub l) := by
    rw [subsourceProb_def, Measure.real, Measure.real, ← hmarg,
      Measure.map_apply (hS.prodMk hX) (measurable_fst (S_sub l).toFinite.measurableSet)]
    rfl
  refine ⟨hprob, ?_⟩
  rw [← MeasureTheory.integral_add_compl hmeasS hint]
  congr 1
  · refine MeasureTheory.setIntegral_congr_fun hmeasS fun ω hω ↦ ?_
    exact shiftedDistortion_of_mem d S_sub D l hω _ _
  · have hcompl : (∫ ω in (S_rv ⁻¹' S_sub l)ᶜ,
        shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω) ∂P) =
        ∫ _ in (S_rv ⁻¹' S_sub l)ᶜ, D l ∂P :=
      MeasureTheory.setIntegral_congr_fun hmeasS.compl fun ω hω ↦
        shiftedDistortion_of_notMem d S_sub D l hω _ _
    rw [hcompl, MeasureTheory.setIntegral_const, smul_eq_mul,
      probReal_compl_eq_one_sub hmeasS, hprob]

/-- **Corollary 7**: on general measurable spaces
`X`, `Xhat` with measurable distortions `d l`, $\Xi(D)$ coincides with the set of random variables
$\hat{X}$ satisfying $S \leftrightarrow X \leftrightarrow \hat{X}$ and
$E[d_{\lambda, D(\lambda)}(X, \hat{X}, S)] \le D(\lambda)$ (with integrable shifted distortion)
for all $\lambda \in \Lambda$. -/
theorem isAdmissibleRV_iff_shiftedDistortion {Ω : Type*} [Finite S] [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ)
    (hd_meas : ∀ l, Measurable (Function.uncurry (d l)))
    (S_sub : Λ → Set S) (D : Λ → ℝ)
    (S_rv : Ω → S) (X_rv : Ω → X) (Xhat_rv : Ω → Xhat) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsAdmissibleRV μ d S_sub D S_rv X_rv Xhat_rv P ↔
      Measurable S_rv ∧ Measurable X_rv ∧ Measurable Xhat_rv ∧
      P.map (fun ω ↦ (S_rv ω, X_rv ω)) = μ ∧
      SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
        (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P ∧
      ∀ l : Λ,
        Integrable (fun ω ↦ shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω)) P ∧
        (∫ ω, shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω) ∂P) ≤ D l := by
  classical
  rw [isAdmissibleRV_iff]
  refine ⟨fun ⟨hS, hX, hXhat, hmarg, hCI, hact⟩ ↦ ⟨hS, hX, hXhat, hmarg, hCI, fun l ↦ ?_⟩,
    fun ⟨hS, hX, hXhat, hmarg, hCI, hall⟩ ↦ ⟨hS, hX, hXhat, hmarg, hCI, fun l hl ↦ ?_⟩⟩
  · have hmeasS : MeasurableSet (S_rv ⁻¹' S_sub l) := hS (S_sub l).toFinite.measurableSet
    have hprob : P.real (S_rv ⁻¹' S_sub l) = subsourceProb μ (S_sub l) := by
      rw [subsourceProb_def, Measure.real, Measure.real, ← hmarg,
        Measure.map_apply (hS.prodMk hX) (measurable_fst (S_sub l).toFinite.measurableSet)]
      rfl
    by_cases hl : l ∈ activeCriteria μ S_sub
    · obtain ⟨hint_map, hle⟩ := hact l hl
      have hp_pos : 0 < subsourceProb μ (S_sub l) := (mem_activeCriteria_iff _ _ _).mp hl
      have hP_ne : P (S_rv ⁻¹' S_sub l) ≠ 0 := by
        intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hprob; linarith
      have hint_cond : Integrable (fun ω ↦ d l (X_rv ω) (Xhat_rv ω)) (P[|S_rv ⁻¹' S_sub l]) :=
        (integrable_map_measure hint_map.aestronglyMeasurable
          (hX.prodMk hXhat).aemeasurable).mp hint_map
      have hint_on : IntegrableOn (fun ω ↦ d l (X_rv ω) (Xhat_rv ω)) (S_rv ⁻¹' S_sub l) P := by
        have hinv_ne : (P (S_rv ⁻¹' S_sub l))⁻¹ ≠ 0 :=
          ENNReal.inv_ne_zero.mpr (measure_ne_top P _)
        have hinv_top : (P (S_rv ⁻¹' S_sub l))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hP_ne
        exact (integrable_smul_measure hinv_ne hinv_top).mp hint_cond
      have hint_sh_on : IntegrableOn
          (fun ω ↦ shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω))
          (S_rv ⁻¹' S_sub l) P :=
        hint_on.congr_fun (fun ω hω ↦ (shiftedDistortion_of_mem d S_sub D l hω _ _).symm) hmeasS
      have hint_sh_compl : IntegrableOn
          (fun ω ↦ shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω))
          (S_rv ⁻¹' S_sub l)ᶜ P :=
        (integrableOn_const (C := D l) (hs := measure_ne_top P _)).congr_fun
          (fun ω hω ↦ (shiftedDistortion_of_notMem d S_sub D l hω _ _).symm) hmeasS.compl
      have hint_sh : Integrable
          (fun ω ↦ shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω)) P := by
        rw [← integrableOn_univ, ← Set.union_compl_self (S_rv ⁻¹' S_sub l)]
        exact hint_sh_on.union hint_sh_compl
      refine ⟨hint_sh, ?_⟩
      obtain ⟨_, hsplit⟩ := shiftedDistortion_integral_decomp μ d S_sub D hS hX hmarg l hint_sh
      rw [hsplit]
      have hcond : (∫ ω, d l (X_rv ω) (Xhat_rv ω) ∂(P[|S_rv ⁻¹' S_sub l])) =
          (subsourceProb μ (S_sub l))⁻¹ *
            (∫ ω in S_rv ⁻¹' S_sub l, d l (X_rv ω) (Xhat_rv ω) ∂P) := by
        change ∫ ω, d l (X_rv ω) (Xhat_rv ω)
          ∂((P (S_rv ⁻¹' S_sub l))⁻¹ • P.restrict (S_rv ⁻¹' S_sub l)) = _
        rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
          hprob, smul_eq_mul]
      rw [hcond, inv_mul_le_iff₀ hp_pos] at hle
      nlinarith
    · have hp0 : subsourceProb μ (S_sub l) = 0 := by
        rw [mem_activeCriteria_iff, not_lt] at hl
        exact le_antisymm hl (subsourceProb_nonneg μ (S_sub l))
      have hP0 : P (S_rv ⁻¹' S_sub l) = 0 := by
        rw [Measure.real, hp0, ENNReal.toReal_eq_zero_iff] at hprob
        exact hprob.resolve_right (measure_ne_top P _)
      have hae : (fun ω ↦ shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω)) =ᵐ[P]
          fun _ ↦ D l := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) hP0
        by_contra hnot
        exact hω (shiftedDistortion_of_notMem d S_sub D l hnot _ _)
      have hint_sh : Integrable
          (fun ω ↦ shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω)) P :=
        (integrable_const (D l)).congr hae.symm
      refine ⟨hint_sh, ?_⟩
      rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const,
        probReal_univ, one_smul]
  · obtain ⟨hint_sh, hle_sh⟩ := hall l
    have hmeasS : MeasurableSet (S_rv ⁻¹' S_sub l) := hS (S_sub l).toFinite.measurableSet
    have hp_pos : 0 < subsourceProb μ (S_sub l) := (mem_activeCriteria_iff _ _ _).mp hl
    obtain ⟨hprob, hsplit⟩ := shiftedDistortion_integral_decomp μ d S_sub D hS hX hmarg l hint_sh
    have hP_ne : P (S_rv ⁻¹' S_sub l) ≠ 0 := by
      intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hprob; linarith
    have hint_on : IntegrableOn (fun ω ↦ d l (X_rv ω) (Xhat_rv ω)) (S_rv ⁻¹' S_sub l) P :=
      hint_sh.integrableOn.congr_fun
        (fun ω hω ↦ shiftedDistortion_of_mem d S_sub D l hω _ _) hmeasS
    have hint_cond : Integrable (fun ω ↦ d l (X_rv ω) (Xhat_rv ω)) (P[|S_rv ⁻¹' S_sub l]) :=
      hint_on.smul_measure (ENNReal.inv_ne_top.mpr hP_ne)
    have hint_map : Integrable (Function.uncurry (d l))
        ((P[|S_rv ⁻¹' S_sub l]).map (fun ω ↦ (X_rv ω, Xhat_rv ω))) :=
      (integrable_map_measure (hd_meas l).aestronglyMeasurable
        (hX.prodMk hXhat).aemeasurable).mpr hint_cond
    refine ⟨hint_map, ?_⟩
    have hcond : (∫ ω, d l (X_rv ω) (Xhat_rv ω) ∂(P[|S_rv ⁻¹' S_sub l])) =
        (subsourceProb μ (S_sub l))⁻¹ *
          (∫ ω in S_rv ⁻¹' S_sub l, d l (X_rv ω) (Xhat_rv ω) ∂P) := by
      change ∫ ω, d l (X_rv ω) (Xhat_rv ω)
        ∂((P (S_rv ⁻¹' S_sub l))⁻¹ • P.restrict (S_rv ⁻¹' S_sub l)) = _
      rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
        hprob, smul_eq_mul]
    rw [hsplit] at hle_sh
    rw [hcond, inv_mul_le_iff₀ hp_pos]
    nlinarith

/-- Test-channel feasibility predicate on finite alphabets corresponding to $\Xi(D)$ via
`shiftedDistortion`. -/
def IsFeasibleChannel [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (W : DiscreteChannel X Xhat) : Prop :=
  ∀ l : Λ, sideInfoDistortion pSX W (shiftedDistortion d S_sub D l) ≤ D l

/-- Definitional unfolding of `IsFeasibleChannel`. -/
lemma isFeasibleChannel_def [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (W : DiscreteChannel X Xhat) :
    IsFeasibleChannel pSX d S_sub D W =
      (∀ l : Λ, sideInfoDistortion pSX W (shiftedDistortion d S_sub D l) ≤ D l) := rfl

/-- Characterization of `IsFeasibleChannel` via `activeCriteria`: for `l ∉ activeCriteria`,
the shifted distortion constraint holds with equality `D l ≤ D l`. -/
theorem isFeasibleChannel_iff_active [Fintype S] [Fintype X] [Fintype Xhat] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (W : DiscreteChannel X Xhat) :
    IsFeasibleChannel pSX d S_sub D W ↔
      ∀ l ∈ activeCriteria pSX.toMeasure S_sub,
        (∑ s : S, ∑ x : X, ∑ xhat : Xhat,
          (S_sub l).indicator (fun _ ↦ (pSX (s, x)).toReal * (W x xhat).toReal * d l x xhat) s) ≤
          subsourceProb pSX.toMeasure (S_sub l) * D l := by
  classical
  have hdecomp : ∀ l : Λ,
      sideInfoDistortion pSX W (shiftedDistortion d S_sub D l) =
        (∑ s : S, ∑ x : X, ∑ xhat : Xhat,
          (S_sub l).indicator (fun _ ↦ (pSX (s, x)).toReal * (W x xhat).toReal * d l x xhat) s) +
          (1 - subsourceProb pSX.toMeasure (S_sub l)) * D l := by
    intro l
    have hnot : 1 - subsourceProb pSX.toMeasure (S_sub l) =
        ∑ s : S, ∑ x : X, (S_sub l)ᶜ.indicator (fun _ ↦ (pSX (s, x)).toReal) s := by
      rw [subsourceProb_toMeasure, Fintype.sum_prod_type, sub_eq_iff_eq_add,
        ← pmf_sum_toReal_eq_one pSX, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hs : s ∈ S_sub l <;> simp [hs]
    rw [sideInfoDistortion_def, hnot, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hs : s ∈ S_sub l
    · simp only [Set.indicator_of_mem hs, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hs),
        zero_mul, add_zero, shiftedDistortion_of_mem _ _ _ _ hs]
    · simp only [Set.indicator_of_notMem hs, Set.indicator_of_mem (Set.mem_compl hs),
        Finset.sum_const_zero, zero_add, shiftedDistortion_of_notMem _ _ _ _ hs]
      rw [← Finset.sum_mul, ← Finset.mul_sum, pmf_sum_toReal_eq_one (W x), mul_one]
  rw [isFeasibleChannel_def]
  refine ⟨fun hfeas l _ ↦ by linarith [hdecomp l, hfeas l], fun hact l ↦ ?_⟩
  rw [hdecomp l]
  by_cases hl : l ∈ activeCriteria pSX.toMeasure S_sub
  · linarith [hact l hl]
  · have hp0 : subsourceProb pSX.toMeasure (S_sub l) = 0 :=
      le_antisymm (not_lt.mp ((mem_activeCriteria_iff _ _ _).not.mp hl)) (subsourceProb_nonneg _ _)
    have hall0 := (subsourceProb_toMeasure_eq_zero_iff pSX (S_sub l)).mp hp0
    have hsum0 : (∑ s : S, ∑ x : X, ∑ xhat : Xhat,
        (S_sub l).indicator (fun _ ↦ (pSX (s, x)).toReal * (W x xhat).toReal * d l x xhat) s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        by_cases hs : s ∈ S_sub l <;> simp [hs, hall0]
    rw [hsum0, hp0]
    linarith

private lemma integral_shiftedDistortion_eq_sideInfoDistortion
    [Fintype S] [Fintype X] [Fintype Xhat]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat)
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ) (l : Λ) :
    (∫ t : S × X × Xhat, shiftedDistortion d S_sub D l t.1 t.2.1 t.2.2
      ∂(sideInfoJointPMF pSX W).toMeasure) =
      sideInfoDistortion pSX W (shiftedDistortion d S_sub D l) := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite, Fintype.sum_prod_type,
    sideInfoDistortion_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun xhat _ ↦ ?_
  rw [smul_eq_mul, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    sideInfoJointPMF_apply, ENNReal.toReal_mul]

/-- On the canonical triple `S × X × Xhat` equipped with `(sideInfoJointPMF pSX W).toMeasure`,
`IsFeasibleChannel` is equivalent to `IsAdmissibleRV pSX.toMeasure`. -/
theorem isFeasibleChannel_iff_isAdmissibleRV_canonical [Fintype S] [Fintype X] [Fintype Xhat]
    [Fintype Λ] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (W : DiscreteChannel X Xhat) :
    IsFeasibleChannel pSX d S_sub D W ↔
      IsAdmissibleRV pSX.toMeasure d S_sub D
        (fun t : S × X × Xhat ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2)
        (sideInfoJointPMF pSX W).toMeasure := by
  rw [isAdmissibleRV_iff_shiftedDistortion pSX.toMeasure d
    (fun l ↦ measurable_of_finite_domain (Function.uncurry (d l)))]
  have hS : Measurable (fun t : S × X × Xhat ↦ t.1) := measurable_fst
  have hX : Measurable (fun t : S × X × Xhat ↦ t.2.1) := measurable_snd.fst
  have hXhat : Measurable (fun t : S × X × Xhat ↦ t.2.2) := measurable_snd.snd
  have hmarg : (sideInfoJointPMF pSX W).toMeasure.map (fun t : S × X × Xhat ↦ (t.1, t.2.1)) =
      pSX.toMeasure := by
    rw [PMF.toMeasure_map _ _ (hS.prodMk hX), map_fst_snd_sideInfoJointPMF]
  have hCI : SubsigmaCondIndep (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) ‹_›)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) ‹_›)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) ‹_›)
      (sideInfoJointPMF pSX W).toMeasure := by
    have hmap : (sideInfoJointPMF pSX W).toMeasure.map
        (fun t : S × X × Xhat ↦ (t.1, t.2.1, t.2.2)) = (sideInfoJointPMF pSX W).toMeasure :=
      Measure.map_id
    rw [subsigmaCondIndep_map_triple_iff hS hX hXhat, hmap,
      ← isMarkovTriplePMF_iff_subsigmaCondIndep]
    exact isMarkovTriplePMF_sideInfoJointPMF pSX W
  constructor
  · intro hfeas
    refine ⟨hS, hX, hXhat, hmarg, hCI, fun l ↦ ⟨MeasureTheory.Integrable.of_finite, ?_⟩⟩
    rw [integral_shiftedDistortion_eq_sideInfoDistortion]
    exact hfeas l
  · rintro ⟨_, _, _, _, _, hall⟩ l
    have h := (hall l).2
    rw [integral_shiftedDistortion_eq_sideInfoDistortion] at h
    exact h

/-- Given any finite-alphabet admissible random variable `Xhat_rv ∈ Ξ(D)`, there exists a feasible
test channel `W : DiscreteChannel X Xhat` inducing the exact same joint distribution on
`S × X × Xhat`. -/
theorem exists_feasibleChannel_of_isAdmissibleRV {Ω : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    [Fintype Λ] [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    {pSX : PMF (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S} {D : Λ → ℝ}
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hadm : IsAdmissibleRV pSX.toMeasure d S_sub D S_rv X_rv Xhat_rv P) :
    ∃ W : DiscreteChannel X Xhat, IsFeasibleChannel pSX d S_sub D W ∧
      (sideInfoJointPMF pSX W).toMeasure =
        P.map (fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω)) := by
  classical
  obtain ⟨hS, hX, hXhat, hmarg, hCI, hall⟩ :=
    (isAdmissibleRV_iff_shiftedDistortion pSX.toMeasure d
      (fun l ↦ measurable_of_finite_domain (Function.uncurry (d l)))
      S_sub D S_rv X_rv Xhat_rv P).mp hadm
  let φ : Ω → S × X × Xhat := fun ω ↦ (S_rv ω, X_rv ω, Xhat_rv ω)
  have hφ : Measurable φ := hS.prodMk (hX.prodMk hXhat)
  let π : PMF (S × X × Xhat) := (P.map φ).toPMF
  have hπ_meas : π.toMeasure = P.map φ := Measure.toPMF_toMeasure (P.map φ)
  have hπ_marg : π.map (fun t ↦ (t.1, t.2.1)) = pSX := by
    apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map _ _ (measurable_fst.prodMk measurable_snd.fst), hπ_meas,
      Measure.map_map (measurable_fst.prodMk measurable_snd.fst) hφ]
    exact hmarg
  have hπ_markov : IsMarkovTriplePMF π := by
    rw [isMarkovTriplePMF_iff_subsigmaCondIndep, hπ_meas]
    exact (subsigmaCondIndep_map_triple_iff hS hX hXhat).mp hCI
  obtain ⟨W, hW_eq⟩ := exists_channel_of_isMarkovTriplePMF pSX π hπ_marg hπ_markov
  refine ⟨W, fun l ↦ ?_, ?_⟩
  · have hW_meas : (sideInfoJointPMF pSX W).toMeasure = P.map φ := by rw [hW_eq, hπ_meas]
    have hint : (∫ ω, shiftedDistortion d S_sub D l (S_rv ω) (X_rv ω) (Xhat_rv ω) ∂P) =
        sideInfoDistortion pSX W (shiftedDistortion d S_sub D l) := by
      have hmeas_d : Measurable (fun t : S × X × Xhat ↦
          shiftedDistortion d S_sub D l t.1 t.2.1 t.2.2) :=
        measurable_of_finite_domain _
      rw [← integral_map hφ.aemeasurable hmeas_d.aestronglyMeasurable, ← hW_meas]
      exact integral_shiftedDistortion_eq_sideInfoDistortion pSX W d S_sub D l
    rw [← hint]
    exact (hall l).2
  · rw [hW_eq, hπ_meas]

/-- Finite-alphabet bridge: `optRD pSX.toMeasure` coincides with the discrete side-information
rate-distortion function `sideInfoRD pSX (shiftedDistortion d S_sub D) D`. -/
theorem optRD_toMeasure_eq_sideInfoRD [Fintype S] [Fintype X] [Fintype Xhat] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ) :
    optRD pSX.toMeasure d S_sub D = sideInfoRD pSX (shiftedDistortion d S_sub D) D := by
  rw [optRD_def, sideInfoRD_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨W, hfeas, rfl⟩
    refine sInf_le ⟨(sideInfoJointPMF pSX W).toMeasure, inferInstance,
      (isFeasibleChannel_iff_isAdmissibleRV_canonical pSX d S_sub D W).mp hfeas, ?_⟩
    rw [← bitMutualInfo_channelJointPMF, ← map_snd_sideInfoJointPMF pSX W,
      ← PMF.toMeasure_map _ _ measurable_snd, bitMutualInfoRV_def]
  · refine le_sInf ?_
    rintro _ ⟨ν, hν, hadm, rfl⟩
    obtain ⟨W, hfeas, hmeas⟩ := exists_feasibleChannel_of_isAdmissibleRV hadm
    have hId : ν.map (fun t : S × X × Xhat ↦ (t.1, t.2.1, t.2.2)) = ν := Measure.map_id
    rw [hId] at hmeas
    refine sInf_le ⟨W, hfeas, ?_⟩
    rw [← hmeas, bitMutualInfoRV_def,
      show (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = Prod.snd from rfl,
      PMF.toMeasure_map _ _ measurable_snd, map_snd_sideInfoJointPMF, bitMutualInfo_channelJointPMF]

/-- Finite-alphabet bridge: `ctcRD pSX.toMeasure` coincides with the discrete test-channel infimum
of `I(X; Xhat, c(X))`. -/
theorem ctcRD_toMeasure_eq_sInf_channel [Fintype S] [Fintype X] [Fintype Xhat] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    [MeasurableSpace U]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    (cls : X → U) (D : Λ → ℝ) :
    ctcRD pSX.toMeasure d S_sub cls D =
      sInf {r : ℝ≥0∞ | ∃ W : DiscreteChannel X Xhat,
        IsFeasibleChannel pSX d S_sub D W ∧
        r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
          (fun t ↦ (t.2.2, cls t.2.1)) (sideInfoJointPMF pSX W).toMeasure} := by
  rw [ctcRD_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨W, hfeas, rfl⟩
    exact sInf_le ⟨(sideInfoJointPMF pSX W).toMeasure, inferInstance,
      (isFeasibleChannel_iff_isAdmissibleRV_canonical pSX d S_sub D W).mp hfeas, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨ν, hν, hadm, rfl⟩
    obtain ⟨W, hfeas, hmeas⟩ := exists_feasibleChannel_of_isAdmissibleRV hadm
    have hId : ν.map (fun t : S × X × Xhat ↦ (t.1, t.2.1, t.2.2)) = ν := Measure.map_id
    rw [hId] at hmeas
    exact sInf_le ⟨W, hfeas, by rw [hmeas]⟩

/-- Finite-alphabet bridge: `labelRD pSX.toMeasure` coincides with the discrete test-channel
infimum of `I(X; Xhat | c(X))`. -/
theorem labelRD_toMeasure_eq_sInf_channel [Fintype S] [Fintype X] [Fintype Xhat] [Fintype U]
    [Fintype Λ] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    (cls : X → U) (D : Λ → ℝ) :
    labelRD pSX.toMeasure d S_sub cls D =
      sInf {r : ℝ≥0∞ | ∃ W : DiscreteChannel X Xhat,
        IsFeasibleChannel pSX d S_sub D W ∧
        r = bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
          (fun t ↦ t.2.2) (fun t ↦ cls t.2.1) (sideInfoJointPMF pSX W).toMeasure} := by
  rw [labelRD_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨W, hfeas, rfl⟩
    exact sInf_le ⟨(sideInfoJointPMF pSX W).toMeasure, inferInstance,
      (isFeasibleChannel_iff_isAdmissibleRV_canonical pSX d S_sub D W).mp hfeas, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨ν, hν, hadm, rfl⟩
    obtain ⟨W, hfeas, hmeas⟩ := exists_feasibleChannel_of_isAdmissibleRV hadm
    have hId : ν.map (fun t : S × X × Xhat ↦ (t.1, t.2.1, t.2.2)) = ν := Measure.map_id
    rw [hId] at hmeas
    exact sInf_le ⟨W, hfeas, by rw [hmeas]⟩

end RDFunctions

section BlockToVLC

variable {X Xhat : Type*}

/-- Maximum encoded codeword length $\max_{\boldsymbol{x} \in \mathcal{X}^n} |f(\boldsymbol{x})|$
over length-$n$ inputs (`\eqref{e:results.theorems.rate}`, `\eqref{e:sketches.general.rate}`). -/
def maxCodeLength [Fintype X] (f : List X → List Bool) (n : ℕ) : ℕ :=
  Finset.univ.sup (fun xs : Fin n → X ↦ (f (List.ofFn xs)).length)

/-- Definitional unfolding of `maxCodeLength`. -/
lemma maxCodeLength_def [Fintype X] (f : List X → List Bool) (n : ℕ) :
    maxCodeLength f n = Finset.univ.sup (fun xs : Fin n → X ↦ (f (List.ofFn xs)).length) := rfl

private def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, m => decide (m % 2 = 1) :: natToBits k (m / 2)

private lemma natToBits_length : ∀ (k m : ℕ), (natToBits k m).length = k
  | 0, _ => rfl
  | k + 1, m => by simp [natToBits, natToBits_length k (m / 2)]

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private lemma bitsToNat_natToBits : ∀ (k m : ℕ), bitsToNat (natToBits k m) = m % 2 ^ k
  | 0, m => by simp [natToBits, bitsToNat, Nat.mod_one]
  | k + 1, m => by
    rw [natToBits, bitsToNat, bitsToNat_natToBits k (m / 2)]
    have hmod_bit : (if decide (m % 2 = 1) = true then 1 else 0) = m % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hmod_bit, pow_succ', Nat.mod_mul]

private lemma bitsToNat_natToBits_of_lt {k m : ℕ} (hm : m < 2 ^ k) :
    bitsToNat (natToBits k m) = m := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hm]

private lemma congr_ofFn_family {α β : Type*}
    (F : ∀ n : ℕ, 1 ≤ n → (Fin n → α) → (Fin n → β))
    {m n : ℕ} (h : m = n) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Fin m → α) (g : Fin n → α)
    (hfg : ∀ i : Fin m, f i = g ⟨i.1, h ▸ i.2⟩) :
    List.ofFn (F m hm f) = List.ofFn (F n hn g) := by
  subst h
  have hfun : f = g := funext hfg
  subst hfun
  rfl

private def blockToVLCEncode (M : ℕ → ℕ)
    (f_blk : ∀ n : ℕ, 1 ≤ n → (Fin n → X) → Fin (M n)) (R : ℝ) (xs : List X) : List Bool :=
  if hn : 0 < xs.length then
    eliasGamma (Nat.toPNat xs.length hn) ++
      natToBits (Nat.ceil ((xs.length : ℝ) * R))
        (f_blk xs.length hn (fun i : Fin xs.length ↦ xs[i.1])).1
  else []

private def blockToVLCDecode (M : ℕ → ℕ)
    (φ_blk : ∀ n : ℕ, 1 ≤ n → Fin (M n) → (Fin n → Xhat)) (R : ℝ) (xhat₀ : Xhat)
    (bs : List Bool) : List Xhat :=
  match eliasGammaDecode bs with
  | none => []
  | some (n_pnat, rest) =>
    let n := n_pnat.1
    let k := Nat.ceil ((n : ℝ) * R)
    if rest.length = k then
      let m_nat := bitsToNat rest
      if hm : m_nat < M n then List.ofFn (φ_blk n n_pnat.2 ⟨m_nat, hm⟩)
      else List.replicate n xhat₀
    else List.replicate n xhat₀

/-- **Lemma 1**: given block codes `(M_n, f_n, φ_n)` for
`n ≥ 1` with `1 ≤ M_n ≤ 2^(n * R)`, there exists an `(X, Xhat)`-variable-length code `(f, φ)`
whose normalized maximum codeword length is eventually bounded above with
$\limsup_{n \to \infty} n^{-1} \max_{\boldsymbol{x} \in \mathcal{X}^n} |f(\boldsymbol{x})|
\le R$ and $\varphi(f(\boldsymbol{x})) =
\varphi_{|\boldsymbol{x}|}(f_{|\boldsymbol{x}|}(\boldsymbol{x}))$
for all nonempty $\boldsymbol{x} \in \mathcal{X}^*$. -/
theorem exists_variableLengthCode_of_blockCodes [Fintype X]
    (M : ℕ → ℕ) (hM_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ M n)
    (f_blk : ∀ n : ℕ, 1 ≤ n → (Fin n → X) → Fin (M n))
    (φ_blk : ∀ n : ℕ, 1 ≤ n → Fin (M n) → (Fin n → Xhat))
    (R : ℝ) (hM_le : ∀ n : ℕ, 1 ≤ n → (M n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) :
    ∃ c : VariableLengthCode X Xhat,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ ↦ (maxCodeLength c.encode n : ℝ) / (n : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦ (maxCodeLength c.encode n : ℝ) / (n : ℝ)) Filter.atTop ≤ R ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (xs : Fin n → X),
        c.decode (c.encode (List.ofFn xs)) = List.ofFn (φ_blk n hn (f_blk n hn xs)) := by
  classical
  let xhat₀ : Xhat := φ_blk 1 le_rfl ⟨0, hM_pos 1 le_rfl⟩ 0
  let enc := blockToVLCEncode M f_blk R
  let dec := blockToVLCDecode M φ_blk R xhat₀
  have hdec_enc : ∀ xs : List X,
      dec (enc xs) =
        if hn : 0 < xs.length then
          List.ofFn (φ_blk xs.length hn (f_blk xs.length hn (fun i : Fin xs.length ↦ xs[i.1])))
        else [] := by
    intro xs
    by_cases hn : 0 < xs.length
    · have henc : enc xs = eliasGamma (Nat.toPNat xs.length hn) ++
          natToBits (Nat.ceil ((xs.length : ℝ) * R))
            (f_blk xs.length hn (fun i : Fin xs.length ↦ xs[i.1])).1 := by
        dsimp only [enc, blockToVLCEncode]
        rw [dite_eq_left hn]
      rw [henc, dite_eq_left hn]
      dsimp only [dec, blockToVLCDecode]
      rw [eliasGammaDecode_eliasGamma_append]
      dsimp only [Nat.toPNat]
      set n := xs.length
      set k := Nat.ceil ((n : ℝ) * R)
      set m := f_blk n hn (fun i : Fin n ↦ xs[i.1])
      have hlen_bits : (natToBits k m.1).length = k := natToBits_length k m.1
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlen_bits)]
      have hM_lt_pow : M n ≤ 2 ^ k := by
        have h1 : (M n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := hM_le n hn
        have h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (2 : ℝ) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_ceil _)
        have h3 : (M n : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
          simpa [Real.rpow_natCast] using h1.trans h2
        exact_mod_cast h3
      have hm_lt : m.1 < 2 ^ k := lt_of_lt_of_le m.2 hM_lt_pow
      have hbits_eq : bitsToNat (natToBits k m.1) = m.1 := bitsToNat_natToBits_of_lt hm_lt
      have hm_lt_M : bitsToNat (natToBits k m.1) < M n := by
        rw [hbits_eq]
        exact m.2
      rw [dite_eq_left hm_lt_M]
      congr 2
      exact Fin.ext hbits_eq
    · have henc : enc xs = [] := by
        dsimp only [enc, blockToVLCEncode]
        rw [dite_eq_right hn]
      rw [henc, dite_eq_right hn]
      dsimp only [dec, blockToVLCDecode]
      rw [eliasGammaDecode_nil]
  let c : VariableLengthCode X Xhat :=
    { encode := enc
      decode := dec
      length_eq := fun xs ↦ by
        rw [hdec_enc xs]
        split_ifs with hn
        · simp
        · simp at hn
          simp [hn] }
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (maxCodeLength c.encode n : ℝ) / (n : ℝ) ≤
        R + (2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnR_nn : 0 ≤ (n : ℝ) * R := by
      by_contra hlt
      push Not at hlt
      have hpow : (2 : ℝ) ^ ((n : ℝ) * R) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
      rw [Real.rpow_zero] at hpow
      have h1 : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast hM_pos n hn
      linarith [hM_le n hn]
    have hceil_le : (Nat.ceil ((n : ℝ) * R) : ℝ) ≤ (n : ℝ) * R + 1 :=
      (Nat.ceil_lt_add_one hnR_nn).le
    have hmax_le : (maxCodeLength c.encode n : ℝ) ≤
        (n : ℝ) * R + 2 + 2 * Real.logb 2 (n : ℝ) := by
      have hsup : maxCodeLength c.encode n ≤
          (eliasGamma (Nat.toPNat n hn)).length + Nat.ceil ((n : ℝ) * R) := by
        rw [maxCodeLength_def]
        refine Finset.sup_le fun xs _ ↦ ?_
        change (enc (List.ofFn xs)).length ≤ _
        have hlen_ofFn : 0 < (List.ofFn xs).length := by simp; omega
        have henc_eq : enc (List.ofFn xs) =
            eliasGamma (Nat.toPNat (List.ofFn xs).length hlen_ofFn) ++
              natToBits (Nat.ceil (((List.ofFn xs).length : ℝ) * R))
                (f_blk (List.ofFn xs).length hlen_ofFn (fun i ↦ (List.ofFn xs)[i.1])).1 := by
          dsimp only [enc, blockToVLCEncode]
          rw [dite_eq_left hlen_ofFn]
        rw [henc_eq, List.length_append, natToBits_length]
        have hpnat : Nat.toPNat (List.ofFn xs).length hlen_ofFn = Nat.toPNat n hn :=
          Subtype.ext List.length_ofFn
        rw [hpnat, List.length_ofFn]
      have hsup_real : (maxCodeLength c.encode n : ℝ) ≤
          ((eliasGamma (Nat.toPNat n hn)).length : ℝ) + (Nat.ceil ((n : ℝ) * R) : ℝ) := by
        exact_mod_cast hsup
      have hgam : ((eliasGamma (Nat.toPNat n hn)).length : ℝ) ≤ 1 + 2 * Real.logb 2 (n : ℝ) :=
        eliasGamma_length_le_logb (Nat.toPNat n hn)
      linarith
    calc (maxCodeLength c.encode n : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) * R + 2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hmax_le hn_pos.le
      _ = R + (2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ) := by
          field_simp [hn_pos.ne']
          ring
  have htend : Filter.Tendsto (fun n : ℕ ↦ R + (2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds R) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * (Real.logb 2 (n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have hlog := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      have hlog' : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ))
          Filter.atTop (nhds 0) :=
        hlog.congr fun n ↦ by simp
      simpa using hlog'.const_mul 2
    have hsum : Filter.Tendsto
        (fun n : ℕ ↦ R + ((2 : ℝ) / (n : ℝ) + 2 * (Real.logb 2 (n : ℝ) / (n : ℝ))))
        Filter.atTop (nhds (R + (0 + 0))) :=
      tendsto_const_nhds.add (h1.add h2)
    rw [add_zero, add_zero] at hsum
    exact hsum.congr fun n ↦ by ring
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (maxCodeLength c.encode n : ℝ) / (n : ℝ)) :=
    Filter.IsCoboundedUnder.of_frequently_ge (a := 0)
      (Filter.Eventually.of_forall fun _ ↦ by positivity).frequently
  have hbdd_upper : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ R + (2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ)) :=
    ⟨R + 1, htend.eventually (Iic_mem_nhds (by linarith))⟩
  have hbdd_c : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (maxCodeLength c.encode n : ℝ) / (n : ℝ)) :=
    ⟨R + 1, (hbound.and (htend.eventually (Iic_mem_nhds (by linarith)))).mono
      fun _ ⟨h1, h2⟩ ↦ h1.trans h2⟩
  refine ⟨c, hbdd_c, (Filter.limsup_le_limsup hbound hcob hbdd_upper).trans_eq htend.limsup_eq, ?_⟩
  intro n hn xs
  change dec (enc (List.ofFn xs)) = _
  rw [hdec_enc (List.ofFn xs)]
  have hlen : 0 < (List.ofFn xs).length := by simp; omega
  rw [dite_eq_left hlen]
  refine congr_ofFn_family (fun k hk ys ↦ φ_blk k hk (f_blk k hk ys))
    List.length_ofFn hlen hn _ _ fun i ↦ ?_
  simp

end BlockToVLC

end Papers.arxiv_2405_11818

end

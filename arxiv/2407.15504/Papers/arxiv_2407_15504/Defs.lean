module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alliot Nagle, Adway Girish, Marco
   Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim, "Fundamental Limits of Prompt
   Compression: A Rate-Distortion Framework for Black-Box Language Models", arXiv:2407.15504
   (v1), https://arxiv.org/abs/2407.15504v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-!
# Fundamental Limits of Prompt Compression: Definitions and Operational Rate-Distortion

Core definitions and operational rate-distortion properties for prompt compression in black-box
language models, formalizing Sections 2, 3.1–3.2, and 4.1–4.2 of Nagle, Girish, Bondaschi,
Gastpar, Makkuva, and Kim (*Fundamental Limits of Prompt Compression: A Rate-Distortion Framework
for Black-Box Language Models*, `arXiv:2407.15504v1`).

## Main declarations

* **Token sequences and active prompt sets**: `TokenSeq`, `TokenSeq.len`, `TokenSeq.len_pos`,
  `TokenSeq.singleton`, `BoundedTokenSeq`, `BoundedTokenSeq.toTokenSeq`, `BoundedTokenSeq.len`,
  `BoundedTokenSeq.len_pos`, `BoundedTokenSeq.len_le`, `card_boundedTokenSeq`, `activePrompts`,
  `strictShorterPrompts`, `leLenPrompts`, `card_strictShorterPrompts_boundedTokenSeq`,
  `card_activePrompts_boundedTokenSeq`.
* **Distortion measures and empirical distributions**: `logLoss`, `logLoss_eq_log_one_div`,
  `logLoss_nonneg`, `logLossEReal`, `logLossEReal_eq_coe_logLoss`, `toEReal_pmfCrossEntropy_pure`,
  `toReal_pmfCrossEntropy_eq_expected_logLoss`, `argmaxPMF`, `argmaxPMF_spec`, `zeroOneLoss`,
  `zeroOneLoss_nonneg`, `zeroOneLoss_le_one`, `expected_zeroOneLoss_eq`, `empiricalPMF`,
  `empiricalPMF_apply`.
* **Query-agnostic operational rate-distortion**: `IsCompressor`, `identityCompressor`,
  `isCompressor_identityCompressor`, `marginalX`, `marginalQ`, `marginalXQ`, `condQYGivenX`,
  `condYGivenXQ`, `jointAgnosticPMF`, `compressorRate`, `compressorRate_eq_sum`,
  `compressorDistortion`, `compressorDistortion_eq_sum`, `IsAchievablePair`,
  `achievableDistortionRate`, `distortionRate`, `distortionRateEReal`, `distortionRateEReal_eq_top`,
  `distortionRateEReal_eq_coe`, `minAchievableRate`, `compressorRate_identityCompressor`,
  `minAchievableRate_le_compressorRate`, `exists_isCompressor_rate_eq_minAchievableRate`,
  `achievableDistortionRate_eq_distortionRate`, `distortionRate_le_noCompression`,
  `distortionRate_antitoneOn`, `distortionRate_convexOn`.

## Source correspondence

* Section 2 Notation (`sections/prompt_comp.tex`): `TokenSeq`,
  `TokenSeq.len`, `TokenSeq.singleton`, `BoundedTokenSeq`, `card_boundedTokenSeq`,
  `activePrompts`, `strictShorterPrompts`, `leLenPrompts`.
* Section 3.1 Eq. (1) (`sections/rate_dist.tex`): `logLoss`,
  `logLoss_eq_log_one_div`, `logLossEReal`, `logLossEReal_eq_coe_logLoss`,
  `toEReal_pmfCrossEntropy_pure`, `toReal_pmfCrossEntropy_eq_expected_logLoss`, `argmaxPMF`,
  `zeroOneLoss`, `expected_zeroOneLoss_eq`, `condYGivenXQ`.
* Section 3.2 Eqs. (2)–(3) (`sections/rate_dist.tex`): `IsCompressor`, `identityCompressor`,
  `marginalX`,
  `marginalQ`, `marginalXQ`, `condQYGivenX`, `jointAgnosticPMF`, `compressorRate`,
  `compressorDistortion`, `IsAchievablePair`, `achievableDistortionRate`, `distortionRate`,
  `distortionRateEReal`, `minAchievableRate`, `achievableDistortionRate_eq_distortionRate`,
  `distortionRate_le_noCompression`, `distortionRate_antitoneOn`, `distortionRate_convexOn`.
* Sections 4.1–4.2.2 (`sections/experiments.tex`): `empiricalPMF`,
  `card_strictShorterPrompts_boundedTokenSeq`,
  `card_activePrompts_boundedTokenSeq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2407_15504

/-! ### Token sequences and active prompt sets -/

section TokenSequences

/-- A nonempty finite sequence of tokens over vocabulary `V`. -/
@[ext]
structure TokenSeq (V : Type*) where
  /-- Underlying nonempty list of tokens. -/
  val : List V
  /-- Positivity of the token sequence length. -/
  nonempty : 0 < val.length

/-- Length of a token sequence. -/
@[expose]
def TokenSeq.len {V : Type*} (s : TokenSeq V) : ℕ := s.val.length

theorem TokenSeq.len_def {V : Type*} (s : TokenSeq V) : s.len = s.val.length := (rfl)

/-- Every token sequence has strictly positive length. -/
theorem TokenSeq.len_pos {V : Type*} (s : TokenSeq V) : 0 < s.len := s.nonempty

/-- Single-token sequence consisting of one token `v`. -/
@[expose]
def TokenSeq.singleton {V : Type*} (v : V) : TokenSeq V := ⟨[v], by simp⟩

theorem TokenSeq.singleton_def {V : Type*} (v : V) :
    TokenSeq.singleton v = ⟨[v], by simp⟩ := (rfl)

@[simp]
theorem TokenSeq.len_singleton {V : Type*} (v : V) : (TokenSeq.singleton v).len = 1 := (rfl)

/-- A nonempty finite sequence of tokens over `V` of length at most `maxLen`. -/
@[ext]
structure BoundedTokenSeq (V : Type*) (maxLen : ℕ) where
  /-- Underlying nonempty list of tokens. -/
  val : List V
  /-- Positivity of the token sequence length. -/
  nonempty : 0 < val.length
  /-- Upper bound on the token sequence length. -/
  le_maxLen : val.length ≤ maxLen

/-- Forget the length upper bound on a bounded token sequence. -/
@[expose]
def BoundedTokenSeq.toTokenSeq {V : Type*} {maxLen : ℕ}
    (s : BoundedTokenSeq V maxLen) : TokenSeq V :=
  ⟨s.val, s.nonempty⟩

theorem BoundedTokenSeq.toTokenSeq_def {V : Type*} {maxLen : ℕ}
    (s : BoundedTokenSeq V maxLen) : s.toTokenSeq = ⟨s.val, s.nonempty⟩ := (rfl)

/-- Length of a bounded token sequence. -/
@[expose]
def BoundedTokenSeq.len {V : Type*} {maxLen : ℕ}
    (s : BoundedTokenSeq V maxLen) : ℕ :=
  s.val.length

theorem BoundedTokenSeq.len_def {V : Type*} {maxLen : ℕ}
    (s : BoundedTokenSeq V maxLen) : s.len = s.val.length := (rfl)

/-- Every bounded token sequence has strictly positive length. -/
theorem BoundedTokenSeq.len_pos {V : Type*} {maxLen : ℕ}
    (s : BoundedTokenSeq V maxLen) : 0 < s.len :=
  s.nonempty

/-- Every bounded token sequence has length at most `maxLen`. -/
theorem BoundedTokenSeq.len_le {V : Type*} {maxLen : ℕ}
    (s : BoundedTokenSeq V maxLen) : s.len ≤ maxLen :=
  s.le_maxLen

instance instDecidableEqBoundedTokenSeq {V : Type*} [DecidableEq V] (maxLen : ℕ) :
    DecidableEq (BoundedTokenSeq V maxLen) :=
  fun a b ↦ decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ BoundedTokenSeq.ext h, congrArg BoundedTokenSeq.val⟩

private lemma sigma_fin_ext {maxLen : ℕ} {V : Type*}
    {k₁ k₂ : Fin maxLen} (hk : k₁ = k₂)
    {f₁ : Fin (k₁.1 + 1) → V} {f₂ : Fin (k₂.1 + 1) → V}
    (hf : ∀ (i : ℕ) (h₁ : i < k₁.1 + 1) (h₂ : i < k₂.1 + 1), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩) :
    (⟨k₁, f₁⟩ : Σ k : Fin maxLen, (Fin (k.1 + 1) → V)) = ⟨k₂, f₂⟩ := by
  subst hk
  congr 1
  ext i
  exact hf i.1 i.2 i.2

/-- Equivalence between length-bounded token sequences and length-indexed finite tuples. -/
@[expose]
def boundedTokenSeqEquiv (V : Type*) (maxLen : ℕ) :
    BoundedTokenSeq V maxLen ≃ Σ k : Fin maxLen, (Fin (k.1 + 1) → V) where
  toFun s :=
    ⟨⟨s.val.length - 1, Nat.sub_one_lt_of_le s.nonempty s.le_maxLen⟩,
      fun i ↦ s.val[i.1]'(i.2.trans_eq (Nat.sub_add_cancel s.nonempty))⟩
  invFun p :=
    ⟨List.ofFn p.2, by simp, by simp [Nat.succ_le_of_lt p.1.2]⟩
  left_inv s := by
    refine BoundedTokenSeq.ext (List.ext_getElem (by simp [Nat.sub_add_cancel s.nonempty])
      fun i hi₁ hi₂ ↦ ?_)
    rw [List.getElem_ofFn]
  right_inv p := by
    rcases p with ⟨k, f⟩
    refine sigma_fin_ext (Fin.ext (by simp)) fun i h₁ h₂ ↦ ?_
    rw [List.getElem_ofFn]

instance instFintypeBoundedTokenSeq {V : Type*} [Fintype V] (maxLen : ℕ) :
    Fintype (BoundedTokenSeq V maxLen) :=
  Fintype.ofEquiv (Σ k : Fin maxLen, (Fin (k.1 + 1) → V))
    (boundedTokenSeqEquiv V maxLen).symm

/-- When `V` is nonempty and `0 < maxLen`, there exists at least one bounded token sequence. -/
theorem nonempty_boundedTokenSeq (V : Type*) [Nonempty V] {maxLen : ℕ} (h : 0 < maxLen) :
    Nonempty (BoundedTokenSeq V maxLen) :=
  let ⟨v⟩ := ‹Nonempty V›
  ⟨⟨[v], by simp, h⟩⟩

/-- Cardinality of the set of nonempty token sequences over `V` of length at most `maxLen`. -/
theorem card_boundedTokenSeq (V : Type*) [Fintype V] (maxLen : ℕ) :
    Fintype.card (BoundedTokenSeq V maxLen) =
      ∑ i ∈ Finset.Ico 1 (maxLen + 1), (Fintype.card V) ^ i := by
  rw [Fintype.card_congr (boundedTokenSeqEquiv V maxLen), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Fintype.card V) ^ (k + 1)) maxLen]
  rw [Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- Active candidate prompts for `x`: prompts strictly shorter than `x`, together with `x`. -/
@[expose]
def activePrompts {X : Type*} [Fintype X] [DecidableEq X] (len : X → ℕ) (x : X) : Finset X :=
  Finset.univ.filter (fun m ↦ len m < len x ∨ m = x)

theorem activePrompts_def {X : Type*} [Fintype X] [DecidableEq X] (len : X → ℕ) (x : X) :
    activePrompts len x = Finset.univ.filter (fun m ↦ len m < len x ∨ m = x) := (rfl)

/-- Prompts strictly shorter than `x`. -/
@[expose]
def strictShorterPrompts {X : Type*} [Fintype X] (len : X → ℕ) (x : X) : Finset X :=
  Finset.univ.filter (fun m ↦ len m < len x)

theorem strictShorterPrompts_def {X : Type*} [Fintype X] (len : X → ℕ) (x : X) :
    strictShorterPrompts len x = Finset.univ.filter (fun m ↦ len m < len x) := (rfl)

/-- Prompts of length at most that of `x`. -/
@[expose]
def leLenPrompts {X : Type*} [Fintype X] (len : X → ℕ) (x : X) : Finset X :=
  Finset.univ.filter (fun m ↦ len m ≤ len x)

theorem leLenPrompts_def {X : Type*} [Fintype X] (len : X → ℕ) (x : X) :
    leLenPrompts len x = Finset.univ.filter (fun m ↦ len m ≤ len x) := (rfl)

@[simp, grind =]
theorem mem_activePrompts {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (x m : X) :
    m ∈ activePrompts len x ↔ len m < len x ∨ m = x := by
  simp [activePrompts_def]

/-- Every prompt `x` belongs to its own active candidate set. -/
theorem self_mem_activePrompts {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (x : X) : x ∈ activePrompts len x := by
  simp

/-- Every prompt `x` has a nonempty active candidate set (containing `x` itself). -/
theorem activePrompts_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (x : X) : (activePrompts len x).Nonempty :=
  ⟨x, self_mem_activePrompts len x⟩

/-- Every active candidate prompt for `x` has length at most `len x`. -/
theorem len_le_of_mem_activePrompts {X : Type*} [Fintype X] [DecidableEq X]
    {len : X → ℕ} {x m : X} (hm : m ∈ activePrompts len x) : len m ≤ len x := by
  rcases (mem_activePrompts len x m).mp hm with hlt | rfl
  · exact Nat.le_of_lt hlt
  · exact le_rfl

/-- An active candidate prompt for `x` having the same length as `x` must equal `x`. -/
theorem eq_self_of_mem_activePrompts_of_len_eq {X : Type*} [Fintype X] [DecidableEq X]
    {len : X → ℕ} {x m : X} (hm : m ∈ activePrompts len x) (hlen : len m = len x) :
    m = x := by
  rcases (mem_activePrompts len x m).mp hm with hlt | rfl
  · omega
  · rfl

@[simp, grind =]
theorem mem_strictShorterPrompts {X : Type*} [Fintype X] (len : X → ℕ) (x m : X) :
    m ∈ strictShorterPrompts len x ↔ len m < len x := by
  simp [strictShorterPrompts_def]

@[simp, grind =]
theorem mem_leLenPrompts {X : Type*} [Fintype X] (len : X → ℕ) (x m : X) :
    m ∈ leLenPrompts len x ↔ len m ≤ len x := by
  simp [leLenPrompts_def]

private def strictShorterEquivBounded {V : Type*} [Fintype V] {maxLen : ℕ}
    (x : BoundedTokenSeq V maxLen) :
    {m : BoundedTokenSeq V maxLen // m ∈ strictShorterPrompts BoundedTokenSeq.len x} ≃
      BoundedTokenSeq V (x.len - 1) where
  toFun m :=
    ⟨m.1.val, m.1.nonempty,
      Nat.le_pred_of_lt ((mem_strictShorterPrompts BoundedTokenSeq.len x m.1).mp m.2)⟩
  invFun m :=
    ⟨⟨m.val, m.nonempty, m.le_maxLen.trans ((Nat.sub_le x.len 1).trans x.len_le)⟩,
      (mem_strictShorterPrompts BoundedTokenSeq.len x _).mpr
        (Nat.lt_of_le_of_lt m.le_maxLen (Nat.sub_lt x.len_pos Nat.one_pos))⟩
  left_inv _ := Subtype.ext (BoundedTokenSeq.ext rfl)
  right_inv _ := BoundedTokenSeq.ext rfl

/-- Number of token sequences over `V` strictly shorter than `x`. -/
theorem card_strictShorterPrompts_boundedTokenSeq (V : Type*) [Fintype V]
    {maxLen : ℕ} (x : BoundedTokenSeq V maxLen) :
    (strictShorterPrompts BoundedTokenSeq.len x).card =
      ∑ i ∈ Finset.Ico 1 x.len, (Fintype.card V) ^ i := by
  rw [← Fintype.card_coe, Fintype.card_congr (strictShorterEquivBounded x),
    card_boundedTokenSeq, Nat.sub_add_cancel x.len_pos]

/-- Number of active candidate prompts for `x` (strictly shorter prompts plus `x` itself). -/
theorem card_activePrompts_boundedTokenSeq (V : Type*) [Fintype V] [DecidableEq V]
    {maxLen : ℕ} (x : BoundedTokenSeq V maxLen) :
    (activePrompts BoundedTokenSeq.len x).card =
      1 + ∑ i ∈ Finset.Ico 1 x.len, (Fintype.card V) ^ i := by
  have hins : activePrompts BoundedTokenSeq.len x =
      insert x (strictShorterPrompts BoundedTokenSeq.len x) := by
    ext m
    simp [or_comm]
  have hx : x ∉ strictShorterPrompts BoundedTokenSeq.len x := by
    simp
  rw [hins, Finset.card_insert_of_notMem hx, card_strictShorterPrompts_boundedTokenSeq, add_comm]

end TokenSequences

/-! ### Distortion measures and empirical distributions -/

section Distortions

/-- Real-valued logarithmic loss `-\log p(y)` for target `y` and predicted distribution `p`. -/
noncomputable def logLoss {Y : Type*} (y : Y) (p : PMF Y) : ℝ :=
  - Real.log (p y).toReal

theorem logLoss_def {Y : Type*} (y : Y) (p : PMF Y) :
    logLoss y p = - Real.log (p y).toReal := (rfl)

/-- Whenever `0 < p y`, logarithmic loss equals `\log(1 / p(y))` with strictly positive
denominator. -/
theorem logLoss_eq_log_one_div {Y : Type*} {y : Y} {p : PMF Y} (hy : 0 < p y) :
    logLoss y p = Real.log (1 / (p y).toReal) := by
  have hne : (p y).toReal ≠ 0 := (ENNReal.toReal_pos hy.ne' (p.apply_ne_top y)).ne'
  rw [logLoss_def, Real.log_div one_ne_zero hne, Real.log_one, zero_sub]

/-- Logarithmic loss is nonnegative whenever `p y > 0`. -/
theorem logLoss_nonneg {Y : Type*} {y : Y} {p : PMF Y} (hy : 0 < p y) :
    0 ≤ logLoss y p := by
  rw [logLoss_def, neg_nonneg]
  have hpos : 0 < (p y).toReal := ENNReal.toReal_pos hy.ne' (p.apply_ne_top y)
  have hle : (p y).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one y)
  exact Real.log_nonpos hpos.le hle

/-- Extended real-valued logarithmic loss taking value `⊤` when `p y = 0`. -/
noncomputable def logLossEReal {Y : Type*} (y : Y) (p : PMF Y) : EReal :=
  if p y = 0 then ⊤ else ((- Real.log (p y).toReal : ℝ) : EReal)

theorem logLossEReal_def {Y : Type*} (y : Y) (p : PMF Y) :
    logLossEReal y p = if p y = 0 then ⊤ else ((- Real.log (p y).toReal : ℝ) : EReal) := (rfl)

/-- Whenever `0 < p y`, `logLossEReal y p` agrees with the coercion of `logLoss y p`. -/
theorem logLossEReal_eq_coe_logLoss {Y : Type*} {y : Y} {p : PMF Y} (hy : 0 < p y) :
    logLossEReal y p = (logLoss y p : EReal) := by
  simp [logLossEReal_def, logLoss_def, hy.ne']

/-- Extended real-valued logarithmic loss is always nonnegative. -/
theorem logLossEReal_nonneg {Y : Type*} (y : Y) (p : PMF Y) : 0 ≤ logLossEReal y p := by
  rw [logLossEReal_def]
  split_ifs with h0
  · exact le_top
  · exact EReal.coe_nonneg.mpr (logLoss_nonneg (pos_iff_ne_zero.mpr h0))

/-- Extended real-valued logarithmic loss `logLossEReal y p` equals the discrete cross-entropy of
the Dirac mass `PMF.pure y` relative to `p`. -/
theorem toEReal_pmfCrossEntropy_pure {Y : Type*} (y : Y) (p : PMF Y) :
    (InformationTheory.pmfCrossEntropy (PMF.pure y) p).toEReal = logLossEReal y p := by
  rw [InformationTheory.pmfCrossEntropy_pure_left, logLossEReal_def]
  split_ifs with h0
  · simp [h0]
  · rw [ENNReal.log_pos_real h0 (p.apply_ne_top y), ← EReal.coe_neg]
    exact EReal.coe_toENNReal (EReal.coe_nonneg.mpr (logLoss_nonneg (pos_iff_ne_zero.mpr h0)))

/-- On a finite outcome type, whenever `q.support ⊆ p.support`, the discrete cross-entropy of `q`
relative to `p` equals the expected logarithmic loss `\sum_y q(y) \log(1 / p(y))`. -/
theorem toReal_pmfCrossEntropy_eq_expected_logLoss {Y : Type*} [Fintype Y] {q p : PMF Y}
    (hsub : q.support ⊆ p.support) :
    (InformationTheory.pmfCrossEntropy q p).toReal = ∑ y : Y, (q y).toReal * logLoss y p := by
  rw [InformationTheory.pmfCrossEntropy_fintype hsub]
  have hsum_eq : ∑ y : Y, -(q y).toReal * Real.log (p y).toReal =
      ∑ y : Y, (q y).toReal * logLoss y p :=
    Finset.sum_congr rfl fun y _ ↦ by rw [logLoss_def]; ring
  rw [hsum_eq, ENNReal.toReal_ofReal]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hqy : q y = 0
  · simp [hqy]
  · exact mul_nonneg ENNReal.toReal_nonneg
      (logLoss_nonneg (pos_iff_ne_zero.mpr (hsub ((q.mem_support_iff y).2 hqy))))

/-- A mode (maximizer of probability mass) of a PMF `p` on a finite nonempty type. -/
noncomputable def argmaxPMF {Y : Type*} [Fintype Y] [Nonempty Y] (p : PMF Y) : Y :=
  (Finset.exists_max_image Finset.univ (fun y ↦ (p y).toReal) Finset.univ_nonempty).choose

/-- Every outcome has probability mass at most that of `argmaxPMF p`. -/
theorem argmaxPMF_spec {Y : Type*} [Fintype Y] [Nonempty Y] (p : PMF Y) :
    ∀ y, (p y).toReal ≤ (p (argmaxPMF p)).toReal :=
  fun y ↦ (Finset.exists_max_image Finset.univ (fun y ↦ (p y).toReal)
    Finset.univ_nonempty).choose_spec.2 y (Finset.mem_univ y)

/-- Zero-one prediction error indicator `1{y ≠ argmax p}`. -/
noncomputable def zeroOneLoss {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (y : Y) (p : PMF Y) : ℝ :=
  if y = argmaxPMF p then 0 else 1

theorem zeroOneLoss_def {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (y : Y) (p : PMF Y) :
    zeroOneLoss y p = if y = argmaxPMF p then 0 else 1 := (rfl)

/-- Zero-one loss is always nonnegative. -/
theorem zeroOneLoss_nonneg {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (y : Y) (p : PMF Y) : 0 ≤ zeroOneLoss y p := by
  rw [zeroOneLoss_def]
  split_ifs <;> norm_num

/-- Zero-one loss is at most one. -/
theorem zeroOneLoss_le_one {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (y : Y) (p : PMF Y) : zeroOneLoss y p ≤ 1 := by
  rw [zeroOneLoss_def]
  split_ifs <;> norm_num

/-- Expected zero-one loss under `q` against prediction `p` equals `1 - q(argmax p)`. -/
theorem expected_zeroOneLoss_eq {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (q p : PMF Y) :
    ∑ y : Y, (q y).toReal * zeroOneLoss y p = 1 - (q (argmaxPMF p)).toReal := by
  have hterm : ∀ y : Y, (q y).toReal * zeroOneLoss y p =
      (q y).toReal - if y = argmaxPMF p then (q y).toReal else 0 := by
    intro y
    rw [zeroOneLoss_def]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, Finset.sum_ite_eq',
    Finset.mem_univ]
  simp

/-- Empirical probability mass function induced by a nonempty list of samples. -/
noncomputable def empiricalPMF {α : Type*} (samples : List α) (h : samples ≠ []) : PMF α := by
  classical
  refine PMF.ofFinset (fun a ↦ (samples.count a : ℝ≥0∞) / samples.length) samples.toFinset ?_ ?_
  · simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hcard : ∀ l : List α, ∑ a ∈ l.toFinset, l.count a = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.toFinset_cons]
        simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons]
        by_cases hx : x ∈ xs.toFinset
        · rw [Finset.insert_eq_of_mem hx, ih, Finset.sum_ite_eq]
          simp [hx]
        · rw [Finset.sum_insert hx, Finset.sum_insert hx]
          have hzero : xs.count x = 0 := List.count_eq_zero.mpr (by simpa using hx)
          have hite : ∑ a ∈ xs.toFinset, (if x = a then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun a ha ↦ by
              split_ifs with heq
              · exact False.elim (hx (heq ▸ ha))
              · rfl
          rw [hzero, hite, ih]
          simp
    have hcast : ∑ a ∈ samples.toFinset, (samples.count a : ℝ≥0∞) = (samples.length : ℝ≥0∞) := by
      exact_mod_cast hcard samples
    rw [hcast, ← div_eq_mul_inv]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil h).ne')
      (ENNReal.natCast_ne_top _)
  · intro a ha
    have hnot : a ∉ samples := by simpa using ha
    simp [List.count_eq_zero.mpr hnot]

@[simp]
theorem empiricalPMF_apply {α : Type*} [DecidableEq α] (samples : List α) (h : samples ≠ [])
    (a : α) :
    (empiricalPMF samples h a).toReal = (samples.count a : ℝ) / samples.length := by
  dsimp only [empiricalPMF]
  rw [PMF.ofFinset_apply, ENNReal.toReal_div]
  have hbeq : (@instBEqOfDecidableEq α (fun x y ↦ Classical.propDecidable (x = y))) =
      @instBEqOfDecidableEq α ‹DecidableEq α› :=
    congrArg (@instBEqOfDecidableEq α)
      (funext fun x ↦ funext fun y ↦ Subsingleton.elim _ _)
  rw [hbeq]
  simp

end Distortions

/-! ### Query-agnostic operational rate-distortion framework -/

section OperationalRD

/-- A randomized map `comp : X → PMF X` is a valid prompt compressor if it assigns zero mass to
prompts strictly longer than `x` and to prompts of equal length distinct from `x`. -/
def IsCompressor {X : Type*} (len : X → ℕ) (comp : X → PMF X) : Prop :=
  ∀ x m, (len x < len m → comp x m = 0) ∧ (len m = len x → m ≠ x → comp x m = 0)

theorem isCompressor_def {X : Type*} (len : X → ℕ) (comp : X → PMF X) :
    IsCompressor len comp ↔
      ∀ x m, (len x < len m → comp x m = 0) ∧ (len m = len x → m ≠ x → comp x m = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isCompressor_iff {X : Type*} (len : X → ℕ) (comp : X → PMF X) :
    IsCompressor len comp ↔ ∀ x m, comp x m ≠ 0 → len m < len x ∨ m = x := by
  rw [isCompressor_def]
  refine forall₂_congr fun x m ↦ ?_
  by_cases h0 : comp x m = 0 <;> by_cases hmx : m = x <;> simp [h0, hmx]
  omega

/-- A randomized map is a valid compressor iff its support for each `x` lies in `activePrompts`. -/
theorem isCompressor_iff_mem_activePrompts {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (comp : X → PMF X) :
    IsCompressor len comp ↔ ∀ x m, comp x m ≠ 0 → m ∈ activePrompts len x := by
  simp only [isCompressor_iff, mem_activePrompts]

/-- Identity (no-compression) channel sending each prompt deterministically to itself. -/
noncomputable def identityCompressor (X : Type*) : X → PMF X := PMF.pure

theorem identityCompressor_def (X : Type*) :
    identityCompressor X = PMF.pure := (rfl)

@[simp]
theorem identityCompressor_apply (X : Type*) (x : X) :
    identityCompressor X x = PMF.pure x := (rfl)

/-- The identity compressor is a valid compressor for every length function. -/
theorem isCompressor_identityCompressor {X : Type*} (len : X → ℕ) :
    IsCompressor len (identityCompressor X) := by
  rw [isCompressor_iff]
  intro x m hm
  rw [identityCompressor_apply, PMF.pure_apply] at hm
  split_ifs at hm with h
  · exact Or.inr h
  · exact False.elim (hm rfl)

/-- Marginal distribution of the prompt `X` under `P_XQY`. -/
noncomputable def marginalX {X Q Y : Type*} (P_XQY : PMF (X × Q × Y)) : PMF X :=
  P_XQY.map Prod.fst

theorem marginalX_def {X Q Y : Type*} (P_XQY : PMF (X × Q × Y)) :
    marginalX P_XQY = P_XQY.map Prod.fst := (rfl)

@[simp]
theorem marginalX_apply {X Q Y : Type*} [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (x : X) :
    marginalX P_XQY x = ∑ q : Q, ∑ y : Y, P_XQY (x, q, y) := by
  rw [marginalX_def, PMF.map_fst_apply_fintype, Fintype.sum_prod_type]

/-- Marginal distribution of the query `Q` under `P_XQY`. -/
noncomputable def marginalQ {X Q Y : Type*} (P_XQY : PMF (X × Q × Y)) : PMF Q :=
  P_XQY.map fun z ↦ z.2.1

theorem marginalQ_def {X Q Y : Type*} (P_XQY : PMF (X × Q × Y)) :
    marginalQ P_XQY = P_XQY.map fun z ↦ z.2.1 := (rfl)

@[simp]
theorem marginalQ_apply {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) :
    marginalQ P_XQY q = ∑ x : X, ∑ y : Y, P_XQY (x, q, y) := by
  classical
  rw [marginalQ_def, PMF.map_apply, _root_.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [_root_.tsum_prod', tsum_eq_single q]
  · rw [tsum_fintype]
    simp
  · intro q' hq'
    simp [hq'.symm]

/-- Joint marginal distribution of the prompt-query pair `(X, Q)` under `P_XQY`. -/
noncomputable def marginalXQ {X Q Y : Type*} (P_XQY : PMF (X × Q × Y)) : PMF (X × Q) :=
  P_XQY.map fun z ↦ (z.1, z.2.1)

theorem marginalXQ_def {X Q Y : Type*} (P_XQY : PMF (X × Q × Y)) :
    marginalXQ P_XQY = P_XQY.map fun z ↦ (z.1, z.2.1) := (rfl)

@[simp]
theorem marginalXQ_apply {X Q Y : Type*} [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (x : X) (q : Q) :
    marginalXQ P_XQY (x, q) = ∑ y : Y, P_XQY (x, q, y) := by
  classical
  rw [marginalXQ_def, PMF.map_apply, _root_.tsum_prod', tsum_eq_single x]
  · rw [_root_.tsum_prod', tsum_eq_single q]
    · rw [tsum_fintype]
      simp
    · intro q' hq'
      simp [hq'.symm]
  · intro x' hx'
    simp [hx'.symm]

/-- Conditional distribution of `(Q, Y)` given a positive-probability prompt `x`. -/
noncomputable def condQYGivenX {X Q Y : Type*} [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (x : X) (hx : 0 < marginalX P_XQY x) : PMF (Q × Y) :=
  PMF.ofFintype (fun qy : Q × Y ↦ P_XQY (x, qy.1, qy.2) / marginalX P_XQY x) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Fintype.sum_prod_type, ← marginalX_apply,
      ← div_eq_mul_inv]
    exact ENNReal.div_self hx.ne' (PMF.apply_ne_top _ _))

@[simp]
theorem condQYGivenX_apply {X Q Y : Type*} [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (x : X) (hx : 0 < marginalX P_XQY x) (q : Q) (y : Y) :
    condQYGivenX P_XQY x hx (q, y) = P_XQY (x, q, y) / marginalX P_XQY x :=
  PMF.ofFintype_apply _ (q, y)

/-- Real-valued probability mass of `(q, y)` under the conditional distribution given `x`. -/
theorem toReal_condQYGivenX_apply {X Q Y : Type*} [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (x : X) (hx : 0 < marginalX P_XQY x) (q : Q) (y : Y) :
    (condQYGivenX P_XQY x hx (q, y)).toReal =
      (P_XQY (x, q, y)).toReal / (marginalX P_XQY x).toReal := by
  rw [condQYGivenX_apply, ENNReal.toReal_div]

/-- Conditional distribution of answer `Y` given a positive-probability prompt-query pair
`(x, q)`. -/
noncomputable def condYGivenXQ {X Q Y : Type*} [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (x : X) (q : Q) (hxq : 0 < marginalXQ P_XQY (x, q)) : PMF Y :=
  PMF.ofFintype (fun y : Y ↦ P_XQY (x, q, y) / marginalXQ P_XQY (x, q)) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← marginalXQ_apply, ← div_eq_mul_inv]
    exact ENNReal.div_self hxq.ne' (PMF.apply_ne_top _ _))

@[simp]
theorem condYGivenXQ_apply {X Q Y : Type*} [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (x : X) (q : Q) (hxq : 0 < marginalXQ P_XQY (x, q)) (y : Y) :
    condYGivenXQ P_XQY x q hxq y = P_XQY (x, q, y) / marginalXQ P_XQY (x, q) :=
  PMF.ofFintype_apply _ y

/-- Real-valued probability mass of `y` under the conditional distribution given `(x, q)`. -/
theorem toReal_condYGivenXQ_apply {X Q Y : Type*} [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (x : X) (q : Q) (hxq : 0 < marginalXQ P_XQY (x, q)) (y : Y) :
    (condYGivenXQ P_XQY x q hxq y).toReal =
      (P_XQY (x, q, y)).toReal / (marginalXQ P_XQY (x, q)).toReal := by
  rw [condYGivenXQ_apply, ENNReal.toReal_div]

/-- Joint distribution over `(M, X, Q, Y)` induced by a query-agnostic compressor `comp`. -/
noncomputable def jointAgnosticPMF {X Q Y : Type*} (P_XQY : PMF (X × Q × Y))
    (comp : X → PMF X) : PMF (X × X × Q × Y) :=
  P_XQY.bind fun (x, q, y) ↦ (comp x).map fun m ↦ (m, x, q, y)

theorem jointAgnosticPMF_def {X Q Y : Type*} (P_XQY : PMF (X × Q × Y))
    (comp : X → PMF X) :
    jointAgnosticPMF P_XQY comp =
      P_XQY.bind fun (x, q, y) ↦ (comp x).map fun m ↦ (m, x, q, y) := (rfl)

@[simp]
theorem jointAgnosticPMF_apply {X Q Y : Type*} (P_XQY : PMF (X × Q × Y))
    (comp : X → PMF X) (m x : X) (q : Q) (y : Y) :
    jointAgnosticPMF P_XQY comp (m, x, q, y) = P_XQY (x, q, y) * comp x m := by
  classical
  rw [jointAgnosticPMF_def, PMF.bind_apply, tsum_eq_single (x, q, y)]
  · rw [PMF.map_apply, tsum_eq_single m]
    · simp
    · intro m' hm'
      simp [hm'.symm]
  · rintro ⟨x', q', y'⟩ hne
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun m' ↦ by
      split_ifs with h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact False.elim (hne rfl)
      · rfl, mul_zero]

/-- Expected compression rate `\mathbb{E}[\mathrm{len}(M) / \mathrm{len}(X)]` of `comp`. -/
noncomputable def compressorRate {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (comp : X → PMF X) : ℝ :=
  ∑ z : X × X × Q × Y,
    (jointAgnosticPMF P_XQY comp z).toReal * ((len z.1 : ℝ) / (len z.2.1 : ℝ))

theorem compressorRate_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (comp : X → PMF X) :
    compressorRate len P_XQY comp =
      ∑ z : X × X × Q × Y,
        (jointAgnosticPMF P_XQY comp z).toReal * ((len z.1 : ℝ) / (len z.2.1 : ℝ)) := (rfl)

/-- Factorization of the expected compression rate by original prompt `x` and compressed `m`. -/
theorem compressorRate_eq_sum {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (comp : X → PMF X) :
    compressorRate len P_XQY comp =
      ∑ x : X, (marginalX P_XQY x).toReal *
        ∑ m : X, (comp x m).toReal * ((len m : ℝ) / (len x : ℝ)) := by
  rw [compressorRate_def]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmarg : (marginalX P_XQY x).toReal = ∑ q : Q, ∑ y : Y, (P_XQY (x, q, y)).toReal := by
    rw [marginalX_apply, ENNReal.toReal_sum (fun q _ ↦ ENNReal.sum_ne_top.mpr fun y _ ↦
      P_XQY.apply_ne_top _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact ENNReal.toReal_sum fun y _ ↦ P_XQY.apply_ne_top _
  rw [hmarg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [jointAgnosticPMF_apply, ENNReal.toReal_mul, mul_assoc]

/-- Expected distortion `\mathbb{E}[d(Y, \mathrm{llm}(M, Q))]` of `comp` under `P_XQY`. -/
noncomputable def compressorDistortion {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (comp : X → PMF X) : ℝ :=
  ∑ z : X × X × Q × Y,
    (jointAgnosticPMF P_XQY comp z).toReal * d z.2.2.2 (llm z.1 z.2.2.1)

theorem compressorDistortion_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (comp : X → PMF X) :
    compressorDistortion P_XQY llm d comp =
      ∑ z : X × X × Q × Y,
        (jointAgnosticPMF P_XQY comp z).toReal * d z.2.2.2 (llm z.1 z.2.2.1) := (rfl)

/-- Factorization of the expected distortion by original prompt `x` and compressed `m`. -/
theorem compressorDistortion_eq_sum {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (comp : X → PMF X) :
    compressorDistortion P_XQY llm d comp =
      ∑ x : X, ∑ m : X, (comp x m).toReal *
        ∑ q : Q, ∑ y : Y, (P_XQY (x, q, y)).toReal * d y (llm m q) := by
  rw [compressorDistortion_def]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [jointAgnosticPMF_apply, ENNReal.toReal_mul]
  ring

/-- Achievability of a rate-distortion pair `(R, D)` by a valid query-agnostic compressor. -/
def IsAchievablePair {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R D : ℝ) : Prop :=
  ∃ comp, IsCompressor len comp ∧
    compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp ≤ D

theorem isAchievablePair_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R D : ℝ) :
    IsAchievablePair len P_XQY llm d R D ↔
      ∃ comp, IsCompressor len comp ∧
        compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp ≤ D :=
  Iff.rfl

/-- Operational distortion-rate function defined as the infimum of nonnegative achievable `D`. -/
noncomputable def achievableDistortionRate {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) : ℝ :=
  sInf {D : ℝ | 0 ≤ D ∧ IsAchievablePair len P_XQY llm d R D}

theorem achievableDistortionRate_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    achievableDistortionRate len P_XQY llm d R =
      sInf {D : ℝ | 0 ≤ D ∧ IsAchievablePair len P_XQY llm d R D} := (rfl)

/-- Operational distortion-rate function defined directly as the infimum of compressor
distortions subject to `IsCompressor len comp` and `compressorRate len P_XQY comp ≤ R`. -/
noncomputable def distortionRate {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) : ℝ :=
  sInf {D : ℝ | ∃ comp, IsCompressor len comp ∧
    compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D}

theorem distortionRate_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    distortionRate len P_XQY llm d R =
      sInf {D : ℝ | ∃ comp, IsCompressor len comp ∧
        compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D} := (rfl)

/-- Extended real-valued operational distortion-rate function (taking value `⊤` when infeasible). -/
noncomputable def distortionRateEReal {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) : EReal :=
  ⨅ comp : {comp // IsCompressor len comp ∧ compressorRate len P_XQY comp ≤ R},
    (compressorDistortion P_XQY llm d comp.1 : EReal)

theorem distortionRateEReal_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    distortionRateEReal len P_XQY llm d R =
      ⨅ comp : {comp // IsCompressor len comp ∧ compressorRate len P_XQY comp ≤ R},
        (compressorDistortion P_XQY llm d comp.1 : EReal) := (rfl)

/-- Minimum compression rate achievable by any valid compressor under `P_XQY`. -/
noncomputable def minAchievableRate {X Q Y : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) : ℝ :=
  ∑ x : X, (marginalX P_XQY x).toReal *
    ((((activePrompts len x).image len).min'
      ((activePrompts_nonempty len x).image len) : ℕ) : ℝ) / (len x : ℝ)

theorem minAchievableRate_def {X Q Y : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) :
    minAchievableRate len P_XQY =
      ∑ x : X, (marginalX P_XQY x).toReal *
        ((((activePrompts len x).image len).min'
          ((activePrompts_nonempty len x).image len) : ℕ) : ℝ) / (len x : ℝ) := (rfl)

/-- The identity compressor has expected rate `1` when all prompts have positive length. -/
theorem compressorRate_identityCompressor {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (hlen : ∀ x, 0 < len x) :
    compressorRate len P_XQY (identityCompressor X) = 1 := by
  rw [compressorRate_eq_sum]
  have hinner : ∀ x : X,
      ∑ m : X, (identityCompressor X x m).toReal * ((len m : ℝ) / (len x : ℝ)) = 1 := by
    intro x
    classical
    simp only [identityCompressor_apply, PMF.pure_apply]
    rw [Finset.sum_eq_single x]
    · have hne : (len x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hlen x).ne'
      simp [div_self hne]
    · intro m _ hm
      split_ifs with h
      · exact False.elim (hm h)
      · simp
    · simp
  simp_rw [hinner, mul_one, PMF.sum_toReal_eq_one]

/-- Every valid compressor has expected rate at least `minAchievableRate len P_XQY`. -/
theorem minAchievableRate_le_compressorRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) {comp : X → PMF X}
    (hcomp : IsCompressor len comp) :
    minAchievableRate len P_XQY ≤ compressorRate len P_XQY comp := by
  rw [minAchievableRate_def, compressorRate_eq_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let rmin : ℕ := ((activePrompts len x).image len).min'
    ((activePrompts_nonempty len x).image len)
  have hterm : ∀ m : X,
      (comp x m).toReal * ((rmin : ℝ) / (len x : ℝ)) ≤
        (comp x m).toReal * ((len m : ℝ) / (len x : ℝ)) := by
    intro m
    by_cases hm : comp x m = 0
    · simp [hm]
    · have hm_act : m ∈ activePrompts len x :=
        (isCompressor_iff_mem_activePrompts len comp).mp hcomp x m hm
      have hrmin_le : rmin ≤ len m :=
        Finset.min'_le ((activePrompts len x).image len) (len m)
          (Finset.mem_image_of_mem len hm_act)
      have hdiv_le : (rmin : ℝ) / (len x : ℝ) ≤ (len m : ℝ) / (len x : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hrmin_le) (Nat.cast_nonneg (len x))
      exact mul_le_mul_of_nonneg_left hdiv_le ENNReal.toReal_nonneg
  calc
    (rmin : ℝ) / (len x : ℝ)
        = (∑ m : X, (comp x m).toReal) * ((rmin : ℝ) / (len x : ℝ)) := by
          rw [PMF.sum_toReal_eq_one, one_mul]
    _ = ∑ m : X, (comp x m).toReal * ((rmin : ℝ) / (len x : ℝ)) := Finset.sum_mul _ _ _
    _ ≤ ∑ m : X, (comp x m).toReal * ((len m : ℝ) / (len x : ℝ)) :=
          Finset.sum_le_sum fun m _ ↦ hterm m

/-- There exists a deterministic valid compressor achieving rate `minAchievableRate len P_XQY`. -/
theorem exists_isCompressor_rate_eq_minAchievableRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) :
    ∃ comp, IsCompressor len comp ∧
      compressorRate len P_XQY comp = minAchievableRate len P_XQY := by
  classical
  have hpick : ∀ x : X, ∃ m ∈ activePrompts len x,
      len m = ((activePrompts len x).image len).min'
        ((activePrompts_nonempty len x).image len) := fun x ↦
    Finset.mem_image.mp (Finset.min'_mem ((activePrompts len x).image len)
      ((activePrompts_nonempty len x).image len))
  let f : X → X := fun x ↦ (hpick x).choose
  refine ⟨fun x ↦ PMF.pure (f x), ?_, ?_⟩
  · rw [isCompressor_iff_mem_activePrompts]
    intro x m hm
    rw [PMF.pure_apply] at hm
    split_ifs at hm with h
    · exact h ▸ (hpick x).choose_spec.1
    · exact False.elim (hm rfl)
  · rw [compressorRate_eq_sum, minAchievableRate_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_div_assoc]
    congr 1
    rw [Finset.sum_eq_single (f x)]
    · rw [PMF.pure_apply]
      split_ifs with h
      · simp only [ENNReal.toReal_one, one_mul]
        rw [(hpick x).choose_spec.2]
      · exact False.elim (h rfl)
    · intro m _ hm
      rw [PMF.pure_apply]
      split_ifs with h
      · exact False.elim (hm h)
      · simp
    · simp

private lemma compressorDistortion_nonneg {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) (comp : X → PMF X) :
    0 ≤ compressorDistortion P_XQY llm d comp := by
  rw [compressorDistortion_def]
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hd z.2.2.2 (llm z.1 z.2.2.1))

/-- Equivalence of the two operational distortion-rate formulations whenever `d` is nonnegative
and `minAchievableRate len P_XQY ≤ R`. -/
theorem achievableDistortionRate_eq_distortionRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {R : ℝ} (hR : minAchievableRate len P_XQY ≤ R) :
    achievableDistortionRate len P_XQY llm d R = distortionRate len P_XQY llm d R := by
  rw [achievableDistortionRate_def, distortionRate_def]
  set S_ach : Set ℝ := {D : ℝ | 0 ≤ D ∧ IsAchievablePair len P_XQY llm d R D}
  set S_eq : Set ℝ := {D : ℝ | ∃ comp, IsCompressor len comp ∧
    compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D}
  have hsub : S_eq ⊆ S_ach := by
    rintro D ⟨comp, hcomp, hrate, rfl⟩
    exact ⟨compressorDistortion_nonneg P_XQY llm hd comp, comp, hcomp, hrate, le_rfl⟩
  obtain ⟨comp₀, hcomp₀, hrate₀⟩ := exists_isCompressor_rate_eq_minAchievableRate len P_XQY
  have hne_eq : S_eq.Nonempty :=
    ⟨compressorDistortion P_XQY llm d comp₀, comp₀, hcomp₀, hrate₀.le.trans hR, rfl⟩
  have hne_ach : S_ach.Nonempty := hne_eq.mono hsub
  have hbdd_ach : BddBelow S_ach := ⟨0, fun D hD ↦ hD.1⟩
  have hbdd_eq : BddBelow S_eq := ⟨0, fun D hD ↦ (hsub hD).1⟩
  refine le_antisymm (csInf_le_csInf hbdd_ach hne_eq hsub) ?_
  refine le_csInf hne_ach ?_
  rintro D ⟨_, comp, hcomp, hrate, hdist⟩
  have hmem : compressorDistortion P_XQY llm d comp ∈ S_eq := ⟨comp, hcomp, hrate, rfl⟩
  exact (csInf_le hbdd_eq hmem).trans hdist

/-- The operational distortion at rate `1` is at most the distortion of no compression. -/
theorem distortionRate_le_noCompression {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hlen : ∀ x, 0 < len x) (hd : ∀ y p, 0 ≤ d y p) :
    distortionRate len P_XQY llm d 1 ≤
      compressorDistortion P_XQY llm d (identityCompressor X) := by
  rw [distortionRate_def]
  have hbdd : BddBelow {D : ℝ | ∃ comp, IsCompressor len comp ∧
      compressorRate len P_XQY comp ≤ 1 ∧ compressorDistortion P_XQY llm d comp = D} :=
    ⟨0, by rintro D ⟨comp, _, _, rfl⟩; exact compressorDistortion_nonneg P_XQY llm hd comp⟩
  exact csInf_le hbdd ⟨identityCompressor X, isCompressor_identityCompressor len,
    (compressorRate_identityCompressor len P_XQY hlen).le, rfl⟩

/-- The distortion-rate function is antitone (nonincreasing) on `[minAchievableRate, ∞)`. -/
theorem distortionRate_antitoneOn {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) :
    AntitoneOn (distortionRate len P_XQY llm d) (Set.Ici (minAchievableRate len P_XQY)) := by
  intro R₁ hR₁ R₂ _ hR
  rw [distortionRate_def, distortionRate_def]
  obtain ⟨comp₀, hcomp₀, hrate₀⟩ := exists_isCompressor_rate_eq_minAchievableRate len P_XQY
  have hne₁ : {D : ℝ | ∃ comp, IsCompressor len comp ∧
      compressorRate len P_XQY comp ≤ R₁ ∧ compressorDistortion P_XQY llm d comp = D}.Nonempty :=
    ⟨compressorDistortion P_XQY llm d comp₀, comp₀, hcomp₀, hrate₀.le.trans hR₁, rfl⟩
  have hbdd₂ : BddBelow {D : ℝ | ∃ comp, IsCompressor len comp ∧
      compressorRate len P_XQY comp ≤ R₂ ∧ compressorDistortion P_XQY llm d comp = D} :=
    ⟨0, by rintro D ⟨comp, _, _, rfl⟩; exact compressorDistortion_nonneg P_XQY llm hd comp⟩
  refine csInf_le_csInf hbdd₂ hne₁ ?_
  rintro D ⟨comp, hcomp, hrate, rfl⟩
  exact ⟨comp, hcomp, hrate.trans hR, rfl⟩

private noncomputable def mixPMF {α : Type*} (p q : PMF α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : PMF α :=
  have hsum : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have htsum : ∑' x, (ENNReal.ofReal a * p x + ENNReal.ofReal b * q x) = 1 := by
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      p.tsum_coe, q.tsum_coe, mul_one, mul_one, hsum]
  ⟨fun x ↦ ENNReal.ofReal a * p x + ENNReal.ofReal b * q x,
    htsum ▸ CompleteLattice.summable.hasSum⟩

private lemma mixPMF_apply {α : Type*} (p q : PMF α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : α) :
    mixPMF p q ha hb hab x = ENNReal.ofReal a * p x + ENNReal.ofReal b * q x :=
  rfl

private lemma toReal_mixPMF_apply {α : Type*} (p q : PMF α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : α) :
    (mixPMF p q ha hb hab x).toReal = a * (p x).toReal + b * (q x).toReal := by
  rw [mixPMF_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top x))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private lemma isCompressor_mix {X : Type*} {len : X → ℕ} {comp₁ comp₂ : X → PMF X}
    (h₁ : IsCompressor len comp₁) (h₂ : IsCompressor len comp₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsCompressor len (fun x ↦ mixPMF (comp₁ x) (comp₂ x) ha hb hab) := by
  rw [isCompressor_def] at h₁ h₂ ⊢
  intro x m
  refine ⟨fun hlt ↦ ?_, fun heq hne ↦ ?_⟩
  · rw [mixPMF_apply, (h₁ x m).1 hlt, (h₂ x m).1 hlt]
    simp
  · rw [mixPMF_apply, (h₁ x m).2 heq hne, (h₂ x m).2 heq hne]
    simp

private lemma compressorRate_mix {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (comp₁ comp₂ : X → PMF X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    compressorRate len P_XQY (fun x ↦ mixPMF (comp₁ x) (comp₂ x) ha hb hab) =
      a * compressorRate len P_XQY comp₁ + b * compressorRate len P_XQY comp₂ := by
  rw [compressorRate_eq_sum, compressorRate_eq_sum, compressorRate_eq_sum]
  have hinner : ∀ x : X,
      ∑ m : X, (mixPMF (comp₁ x) (comp₂ x) ha hb hab m).toReal *
          ((len m : ℝ) / (len x : ℝ)) =
        a * (∑ m : X, (comp₁ x m).toReal * ((len m : ℝ) / (len x : ℝ))) +
        b * (∑ m : X, (comp₂ x m).toReal * ((len m : ℝ) / (len x : ℝ))) := by
    intro x
    simp_rw [toReal_mixPMF_apply, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib, mul_left_comm _ a, mul_left_comm _ b,
    ← Finset.mul_sum]

private lemma compressorDistortion_mix {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (comp₁ comp₂ : X → PMF X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    compressorDistortion P_XQY llm d (fun x ↦ mixPMF (comp₁ x) (comp₂ x) ha hb hab) =
      a * compressorDistortion P_XQY llm d comp₁ +
        b * compressorDistortion P_XQY llm d comp₂ := by
  rw [compressorDistortion_def, compressorDistortion_def, compressorDistortion_def]
  simp only [Fintype.sum_prod_type]
  simp_rw [jointAgnosticPMF_apply, ENNReal.toReal_mul, toReal_mixPMF_apply]
  have hterm : ∀ m x : X, ∀ q : Q, ∀ y : Y,
      (P_XQY (x, q, y)).toReal * (a * (comp₁ x m).toReal + b * (comp₂ x m).toReal) *
          d y (llm m q) =
        a * ((P_XQY (x, q, y)).toReal * (comp₁ x m).toReal * d y (llm m q)) +
        b * ((P_XQY (x, q, y)).toReal * (comp₂ x m).toReal * d y (llm m q)) :=
    fun m x q y ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The distortion-rate function is convex on `[minAchievableRate, ∞)` when `d` is nonnegative. -/
theorem distortionRate_convexOn {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) :
    ConvexOn ℝ (Set.Ici (minAchievableRate len P_XQY)) (distortionRate len P_XQY llm d) := by
  refine ⟨convex_Ici (minAchievableRate len P_XQY), fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let S : ℝ → Set ℝ := fun R ↦ {D : ℝ | ∃ comp, IsCompressor len comp ∧
    compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D}
  have hS_bdd : ∀ R, BddBelow (S R) := fun R ↦
    ⟨0, by rintro D ⟨comp, _, _, rfl⟩; exact compressorDistortion_nonneg P_XQY llm hd comp⟩
  obtain ⟨comp₀, hcomp₀, hrate₀⟩ := exists_isCompressor_rate_eq_minAchievableRate len P_XQY
  have hS₁ : (S R₁).Nonempty :=
    ⟨compressorDistortion P_XQY llm d comp₀, comp₀, hcomp₀, hrate₀.le.trans hR₁, rfl⟩
  have hS₂ : (S R₂).Nonempty :=
    ⟨compressorDistortion P_XQY llm d comp₀, comp₀, hcomp₀, hrate₀.le.trans hR₂, rfl⟩
  have hpair : ∀ d₁ ∈ S R₁, ∀ d₂ ∈ S R₂,
      distortionRate len P_XQY llm d (a * R₁ + b * R₂) ≤ a * d₁ + b * d₂ := by
    rintro d₁ ⟨comp₁, hc₁, hr₁, rfl⟩ d₂ ⟨comp₂, hc₂, hr₂, rfl⟩
    rw [distortionRate_def]
    refine csInf_le (hS_bdd (a * R₁ + b * R₂))
      ⟨fun x ↦ mixPMF (comp₁ x) (comp₂ x) ha hb hab, isCompressor_mix hc₁ hc₂ ha hb hab, ?_, ?_⟩
    · rw [compressorRate_mix]
      exact add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
    · exact compressorDistortion_mix P_XQY llm d comp₁ comp₂ ha hb hab
  have hstep : ∀ d₂ ∈ S R₂,
      distortionRate len P_XQY llm d (a * R₁ + b * R₂) ≤
        a * distortionRate len P_XQY llm d R₁ + b * d₂ := by
    intro d₂ hd₂
    by_cases ha0 : a = 0
    · obtain ⟨d₁, hd₁⟩ := hS₁
      simpa [ha0] using hpair d₁ hd₁ d₂ hd₂
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hle : (distortionRate len P_XQY llm d (a * R₁ + b * R₂) - b * d₂) / a ≤
          distortionRate len P_XQY llm d R₁ := by
        rw [distortionRate_def (R := R₁)]
        refine le_csInf hS₁ fun d₁ hd₁ ↦ ?_
        rw [div_le_iff₀ hapos, mul_comm d₁ a]
        linarith [hpair d₁ hd₁ d₂ hd₂]
      rw [div_le_iff₀ hapos] at hle
      have hmul : distortionRate len P_XQY llm d R₁ * a =
          a * distortionRate len P_XQY llm d R₁ := mul_comm _ _
      linarith
  by_cases hb0 : b = 0
  · obtain ⟨d₂, hd₂⟩ := hS₂
    simpa [hb0] using hstep d₂ hd₂
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hle : (distortionRate len P_XQY llm d (a * R₁ + b * R₂) -
        a * distortionRate len P_XQY llm d R₁) / b ≤ distortionRate len P_XQY llm d R₂ := by
      rw [distortionRate_def (R := R₂)]
      refine le_csInf hS₂ fun d₂ hd₂ ↦ ?_
      rw [div_le_iff₀ hbpos, mul_comm d₂ b]
      linarith [hstep d₂ hd₂]
    rw [div_le_iff₀ hbpos] at hle
    have hmul : distortionRate len P_XQY llm d R₂ * b =
        b * distortionRate len P_XQY llm d R₂ := mul_comm _ _
    linarith

/-- When `R < minAchievableRate len P_XQY`, no valid compressor achieves rate at most `R`,
so `distortionRateEReal` takes value `⊤`. -/
theorem distortionRateEReal_eq_top {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    {R : ℝ} (hR : R < minAchievableRate len P_XQY) :
    distortionRateEReal len P_XQY llm d R = ⊤ := by
  rw [distortionRateEReal_def]
  have hempty : IsEmpty {comp // IsCompressor len comp ∧ compressorRate len P_XQY comp ≤ R} :=
    ⟨fun ⟨_, hc, hr⟩ ↦ absurd (hr.trans_lt hR)
      (not_lt.mpr (minAchievableRate_le_compressorRate len P_XQY hc))⟩
  exact iInf_of_empty _

/-- When `d` is nonnegative and `minAchievableRate len P_XQY ≤ R`, `distortionRateEReal`
agrees with the coercion of `distortionRate`. -/
theorem distortionRateEReal_eq_coe {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {R : ℝ} (hR : minAchievableRate len P_XQY ≤ R) :
    distortionRateEReal len P_XQY llm d R = (distortionRate len P_XQY llm d R : EReal) := by
  rw [distortionRateEReal_def, distortionRate_def]
  set S_eq : Set ℝ := {D : ℝ | ∃ comp, IsCompressor len comp ∧
    compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D}
  have hbdd : BddBelow S_eq :=
    ⟨0, by rintro D ⟨comp, _, _, rfl⟩; exact compressorDistortion_nonneg P_XQY llm hd comp⟩
  obtain ⟨comp₀, hc₀, hr₀⟩ := exists_isCompressor_rate_eq_minAchievableRate len P_XQY
  have hne : S_eq.Nonempty :=
    ⟨compressorDistortion P_XQY llm d comp₀, comp₀, hc₀, hr₀.le.trans hR, rfl⟩
  set z : EReal := ⨅ comp : {comp // IsCompressor len comp ∧ compressorRate len P_XQY comp ≤ R},
    (compressorDistortion P_XQY llm d comp.1 : EReal)
  have hz_nonneg : (0 : EReal) ≤ z :=
    le_iInf fun c ↦ EReal.coe_nonneg.mpr (compressorDistortion_nonneg P_XQY llm hd c.1)
  have hz_le_top : z ≤ (compressorDistortion P_XQY llm d comp₀ : EReal) :=
    iInf_le_of_le ⟨comp₀, hc₀, hr₀.le.trans hR⟩ le_rfl
  have hz_ne_bot : z ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hz_nonneg)
  have hz_ne_top : z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hz_le_top (EReal.coe_lt_top _))
  refine le_antisymm ?_ (le_iInf fun ⟨comp, hcomp, hrate⟩ ↦
    EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨comp, hcomp, hrate, rfl⟩))
  rw [← EReal.coe_toReal hz_ne_top hz_ne_bot, EReal.coe_le_coe_iff]
  refine le_csInf hne ?_
  rintro D ⟨comp, hcomp, hrate, rfl⟩
  have hle : z ≤ (compressorDistortion P_XQY llm d comp : EReal) :=
    iInf_le_of_le ⟨comp, hcomp, hrate⟩ le_rfl
  simpa using EReal.toReal_le_toReal hle hz_ne_bot (EReal.coe_ne_top _)

end OperationalRD

end Papers.arxiv_2407_15504

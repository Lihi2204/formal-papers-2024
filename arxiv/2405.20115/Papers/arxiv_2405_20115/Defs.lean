module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Pollyceno, Anubhav Chaturvedi,
   Chithra Raj, Pedro R. Dieguez, Marcin Pawłowski, "Security of device-independent quantum key
   distribution via monogamy relations from multipartite information causality",
   arXiv:2405.20115 (v1), https://arxiv.org/abs/2405.20115, DOI:
   https://doi.org/10.1103/jnng-m87v. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import PaperLib.InformationTheory.Coding.CoveringRate

/-!
# Core Definitions for CHSH Monogamy, Multipartite Information Causality, and DIQKD Security

Canonical carriers, Bell correlation tables, CHSH functionals, local-hidden-variable bounds,
no-signaling conditions, linear no-signaling monogamy and PR-box factorization, two-parameter and
three-parameter tripartite slices, deterministic wirings across all tripartite bipartitions, and
monogamy / DIQKD security curves.

## Main declarations

- `TripartiteCorrelation`, `IsBipartiteCorr`, `IsNoSignaling2`, `IsTripartiteCorr`,
  `IsNoSignaling3`, `marginalAB`, `marginalBE`, `marginalAE`, `marginalE`.
- `chshValue`, `chshRelab`, `chshAB`, `chshBE`, `localBound`, `tsirelsonBound`, `nsBound`,
  `detBipartiteCorr`, `IsLocalBipartiteCorr`, `chshValue_le_localBound`,
  `detTripartiteCorr`, `IsLocalTripartiteCorr`.
- `chshBE_le_nsMonogamyBound`, `prBox_factorization_of_chshAB_eq_nsBound`,
  `chshBE_eq_half_of_chshAB_eq_nsBound`.
- `prBox2`, `whiteNoise2`, `isotropicBox2`, `isotropicBox3`, `ghzPR3`, `extraBox3`, `slice3D`.
- `Wiring`, `wiredCorrelation`, `TripartiteBipartition`, `permuteTripartite`,
  `wiredCorrelationBipartition`, `swapBipartiteParties`.
- `nsMonogamyBound`, `bipartiteICMonogamyBound`, `quantumMonogamyBound`, `icSliceBound`,
  `diqkdSecurityCond`, `bitEntropy`.

## Source correspondence

From `main.tex` (`arXiv:2405.20115v1`):
- `\label{eq:chsh}`, `\label{eq:monogamy_T}`, `\label{eq:sec_mono}`, `\label{eq:monogamy_ns}`,
  `\label{eq:monogamy_q}`: `chshValue`, `chshValue_le_localBound`, `chshBE_le_nsMonogamyBound`,
  `prBox_factorization_of_chshAB_eq_nsBound`, `nsMonogamyBound`, `bipartiteICMonogamyBound`,
  `quantumMonogamyBound`, `diqkdSecurityCond`, `bitEntropy`.
- `\label{eq:slice}`: `isotropicBox3`, `chshAB_isotropicBox3`, `chshBE_isotropicBox3`.
- `\label{eq:wiring}`, `\label{fig:wiring}`: `Wiring`, `wiredCorrelation`,
  `TripartiteBipartition`, `wiredCorrelationBipartition`, `swapBipartiteParties`.
- Supplement `\label{ap:lemma1}`–`\label{desiredForm}`: `prBox2`, `whiteNoise2`, `extraBox3`,
  `slice3D`, `ghzPR3`.
-/

@[expose] public section

namespace Papers.arxiv_2405_20115

open scoped BigOperators
open CStarAlgebra

/-! ### Base-2 binary entropy and CHSH constants -/

/-- Base-$2$ binary entropy function $h_2(p) = -p \log_2 p - (1 - p) \log_2 (1 - p)$. -/
noncomputable def bitEntropy (p : ℝ) : ℝ :=
  Real.qaryEntropyBase 2 p

/-- Definitional unfolding of `bitEntropy`. -/
lemma bitEntropy_def (p : ℝ) : bitEntropy p = Real.qaryEntropyBase 2 p := rfl

/-- Local bound $3/4$ for the bipartite CHSH winning probability. -/
noncomputable def localBound : ℝ := 3 / 4

/-- Definitional unfolding of `localBound`. -/
lemma localBound_def : localBound = 3 / 4 := rfl

/-- Tsirelson's quantum bound $\beta_Q = \frac{1}{2}(1 + 1/\sqrt{2})$ for CHSH. -/
noncomputable def tsirelsonBound : ℝ := (1 + 1 / Real.sqrt 2) / 2

/-- Definitional unfolding of `tsirelsonBound`. -/
lemma tsirelsonBound_def : tsirelsonBound = (1 + 1 / Real.sqrt 2) / 2 := rfl

/-- Algebraic no-signaling bound $1$ for the CHSH winning probability. -/
noncomputable def nsBound : ℝ := 1

/-- Definitional unfolding of `nsBound`. -/
lemma nsBound_def : nsBound = 1 := rfl

/-- Explicit numerical range $4/5 < \beta_Q < 6/7$ for Tsirelson's bound. -/
theorem tsirelsonBound_bounds : 4 / 5 < tsirelsonBound ∧ tsirelsonBound < 6 / 7 := by
  rw [tsirelsonBound_def]
  have hlo : (7 : ℝ) / 5 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hhi : Real.sqrt 2 < (3 : ℝ) / 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · have h1 : 1 / Real.sqrt 2 > 2 / 3 := by
      rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) hpos]; linarith
    linarith
  · have h2 : 1 / Real.sqrt 2 < 5 / 7 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith
    linarith

/-! ### Bipartite and tripartite correlation tables -/

/-- A binary-input, binary-output bipartite correlation table on
`CStarAlgebra.BipartiteCorrelation`. -/
abbrev BinaryBipartiteCorr : Type :=
  BipartiteCorrelation Bool Bool Bool Bool

/-- A tripartite correlation table $p(x, y, z, a, b, e) = p(a, b, e \mid x, y, z) \in \mathbb{R}$
with binary inputs $x, y, z$ and binary outputs $a, b, e$. -/
abbrev TripartiteCorrelation : Type :=
  Bool → Bool → Bool → Bool → Bool → Bool → ℝ

/-- A bipartite correlation table is normalized and nonnegative. -/
def IsBipartiteCorr (p : BinaryBipartiteCorr) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧ (∀ x y, ∑ a : Bool, ∑ b : Bool, p x y a b = 1)

/-- Definitional unfolding of `IsBipartiteCorr`. -/
lemma isBipartiteCorr_def (p : BinaryBipartiteCorr) :
    IsBipartiteCorr p =
      ((∀ x y a b, 0 ≤ p x y a b) ∧ (∀ x y, ∑ a : Bool, ∑ b : Bool, p x y a b = 1)) := rfl

/-- Characterization of `IsBipartiteCorr`. -/
@[simp] theorem isBipartiteCorr_iff (p : BinaryBipartiteCorr) :
    IsBipartiteCorr p ↔
      (∀ x y a b, 0 ≤ p x y a b) ∧ (∀ x y, ∑ a : Bool, ∑ b : Bool, p x y a b = 1) := Iff.rfl

/-- Bipartite no-signaling condition: Alice's marginal is independent of $y$ and Bob's marginal is
independent of $x$. -/
def IsNoSignaling2 (p : BinaryBipartiteCorr) : Prop :=
  (∀ x y₁ y₂ a, ∑ b : Bool, p x y₁ a b = ∑ b : Bool, p x y₂ a b) ∧
    (∀ x₁ x₂ y b, ∑ a : Bool, p x₁ y a b = ∑ a : Bool, p x₂ y a b)

/-- Definitional unfolding of `IsNoSignaling2`. -/
lemma isNoSignaling2_def (p : BinaryBipartiteCorr) :
    IsNoSignaling2 p =
      ((∀ x y₁ y₂ a, ∑ b : Bool, p x y₁ a b = ∑ b : Bool, p x y₂ a b) ∧
        (∀ x₁ x₂ y b, ∑ a : Bool, p x₁ y a b = ∑ a : Bool, p x₂ y a b)) := rfl

/-- Characterization of `IsNoSignaling2`. -/
@[simp] theorem isNoSignaling2_iff (p : BinaryBipartiteCorr) :
    IsNoSignaling2 p ↔
      (∀ x y₁ y₂ a, ∑ b : Bool, p x y₁ a b = ∑ b : Bool, p x y₂ a b) ∧
        (∀ x₁ x₂ y b, ∑ a : Bool, p x₁ y a b = ∑ a : Bool, p x₂ y a b) := Iff.rfl

/-- A tripartite correlation table is normalized and nonnegative. -/
def IsTripartiteCorr (p : TripartiteCorrelation) : Prop :=
  (∀ x y z a b e, 0 ≤ p x y z a b e) ∧
    (∀ x y z, ∑ a : Bool, ∑ b : Bool, ∑ e : Bool, p x y z a b e = 1)

/-- Definitional unfolding of `IsTripartiteCorr`. -/
lemma isTripartiteCorr_def (p : TripartiteCorrelation) :
    IsTripartiteCorr p =
      ((∀ x y z a b e, 0 ≤ p x y z a b e) ∧
        (∀ x y z, ∑ a : Bool, ∑ b : Bool, ∑ e : Bool, p x y z a b e = 1)) := rfl

/-- Characterization of `IsTripartiteCorr`. -/
@[simp] theorem isTripartiteCorr_iff (p : TripartiteCorrelation) :
    IsTripartiteCorr p ↔
      (∀ x y z a b e, 0 ≤ p x y z a b e) ∧
        (∀ x y z, ∑ a : Bool, ∑ b : Bool, ∑ e : Bool, p x y z a b e = 1) := Iff.rfl

/-- Tripartite no-signaling condition: every two-party marginal is independent of the remaining
party's input (and hence every single-party marginal depends only on that party's input). -/
def IsNoSignaling3 (p : TripartiteCorrelation) : Prop :=
  (∀ x y z₁ z₂ a b, ∑ e : Bool, p x y z₁ a b e = ∑ e : Bool, p x y z₂ a b e) ∧
    (∀ x y₁ y₂ z a e, ∑ b : Bool, p x y₁ z a b e = ∑ b : Bool, p x y₂ z a b e) ∧
    (∀ x₁ x₂ y z b e, ∑ a : Bool, p x₁ y z a b e = ∑ a : Bool, p x₂ y z a b e)

/-- Definitional unfolding of `IsNoSignaling3`. -/
lemma isNoSignaling3_def (p : TripartiteCorrelation) :
    IsNoSignaling3 p =
      ((∀ x y z₁ z₂ a b, ∑ e : Bool, p x y z₁ a b e = ∑ e : Bool, p x y z₂ a b e) ∧
        (∀ x y₁ y₂ z a e, ∑ b : Bool, p x y₁ z a b e = ∑ b : Bool, p x y₂ z a b e) ∧
        (∀ x₁ x₂ y z b e, ∑ a : Bool, p x₁ y z a b e = ∑ a : Bool, p x₂ y z a b e)) := rfl

/-- Characterization of `IsNoSignaling3`. -/
@[simp] theorem isNoSignaling3_iff (p : TripartiteCorrelation) :
    IsNoSignaling3 p ↔
      (∀ x y z₁ z₂ a b, ∑ e : Bool, p x y z₁ a b e = ∑ e : Bool, p x y z₂ a b e) ∧
        (∀ x y₁ y₂ z a e, ∑ b : Bool, p x y₁ z a b e = ∑ b : Bool, p x y₂ z a b e) ∧
        (∀ x₁ x₂ y z b e, ∑ a : Bool, p x₁ y z a b e = ∑ a : Bool, p x₂ y z a b e) := Iff.rfl

/-- Two-party $\mathcal{AB}$ marginal of a tripartite correlation (fixing $z = \mathrm{false}$,
justified under no-signaling). -/
noncomputable def marginalAB (p : TripartiteCorrelation) : BinaryBipartiteCorr :=
  fun x y a b ↦ ∑ e : Bool, p x y false a b e

/-- Definitional unfolding of `marginalAB`. -/
lemma marginalAB_def (p : TripartiteCorrelation) :
    marginalAB p = fun x y a b ↦ ∑ e : Bool, p x y false a b e := rfl

/-- Pointwise evaluation of `marginalAB`. -/
@[simp] lemma marginalAB_apply (p : TripartiteCorrelation) (x y a b : Bool) :
    marginalAB p x y a b = ∑ e : Bool, p x y false a b e := rfl

/-- Two-party $\mathcal{BE}$ marginal of a tripartite correlation (fixing $x = \mathrm{false}$,
with first party $\mathcal{B}$ and second party $\mathcal{E}$). -/
noncomputable def marginalBE (p : TripartiteCorrelation) : BinaryBipartiteCorr :=
  fun y z b e ↦ ∑ a : Bool, p false y z a b e

/-- Definitional unfolding of `marginalBE`. -/
lemma marginalBE_def (p : TripartiteCorrelation) :
    marginalBE p = fun y z b e ↦ ∑ a : Bool, p false y z a b e := rfl

/-- Pointwise evaluation of `marginalBE`. -/
@[simp] lemma marginalBE_apply (p : TripartiteCorrelation) (y z b e : Bool) :
    marginalBE p y z b e = ∑ a : Bool, p false y z a b e := rfl

/-- Two-party $\mathcal{AE}$ marginal of a tripartite correlation (fixing $y = \mathrm{false}$,
justified under no-signaling). -/
noncomputable def marginalAE (p : TripartiteCorrelation) : BinaryBipartiteCorr :=
  fun x z a e ↦ ∑ b : Bool, p x false z a b e

/-- Definitional unfolding of `marginalAE`. -/
lemma marginalAE_def (p : TripartiteCorrelation) :
    marginalAE p = fun x z a e ↦ ∑ b : Bool, p x false z a b e := rfl

/-- Pointwise evaluation of `marginalAE`. -/
@[simp] lemma marginalAE_apply (p : TripartiteCorrelation) (x z a e : Bool) :
    marginalAE p x z a e = ∑ b : Bool, p x false z a b e := rfl

/-- Single-party $\mathcal{E}$ marginal of a tripartite correlation (fixing
$x = y = \mathrm{false}$, justified under no-signaling). -/
noncomputable def marginalE (p : TripartiteCorrelation) : Bool → Bool → ℝ :=
  fun z e ↦ ∑ a : Bool, ∑ b : Bool, p false false z a b e

/-- Definitional unfolding of `marginalE`. -/
lemma marginalE_def (p : TripartiteCorrelation) :
    marginalE p = fun z e ↦ ∑ a : Bool, ∑ b : Bool, p false false z a b e := rfl

/-- Pointwise evaluation of `marginalE`. -/
@[simp] lemma marginalE_apply (p : TripartiteCorrelation) (z e : Bool) :
    marginalE p z e = ∑ a : Bool, ∑ b : Bool, p false false z a b e := rfl

/-- Under `IsNoSignaling3`, `marginalAB p` is independent of the choice of Eve's input $z$. -/
theorem marginalAB_eq_sum_z (p : TripartiteCorrelation) (hns : IsNoSignaling3 p)
    (x y z a b : Bool) : marginalAB p x y a b = ∑ e : Bool, p x y z a b e := by
  rw [marginalAB_apply]; exact hns.1 x y false z a b

/-- Under `IsNoSignaling3`, `marginalBE p` is independent of the choice of Alice's input $x$. -/
theorem marginalBE_eq_sum_x (p : TripartiteCorrelation) (hns : IsNoSignaling3 p)
    (x y z b e : Bool) : marginalBE p y z b e = ∑ a : Bool, p x y z a b e := by
  rw [marginalBE_apply]; exact hns.2.2 false x y z b e

/-- Under `IsNoSignaling3`, `marginalAE p` is independent of the choice of Bob's input $y$. -/
theorem marginalAE_eq_sum_y (p : TripartiteCorrelation) (hns : IsNoSignaling3 p)
    (x y z a e : Bool) : marginalAE p x z a e = ∑ b : Bool, p x y z a b e := by
  rw [marginalAE_apply]; exact hns.2.1 x false y z a e

/-- Under `IsNoSignaling3`, `marginalE p` is independent of Alice's and Bob's inputs $(x, y)$. -/
theorem marginalE_eq_sum_xy (p : TripartiteCorrelation) (hns : IsNoSignaling3 p)
    (x y z e : Bool) : marginalE p z e = ∑ a : Bool, ∑ b : Bool, p x y z a b e := by
  rw [marginalE_apply]
  have h1 : (∑ a : Bool, ∑ b : Bool, p false false z a b e) =
      ∑ a : Bool, ∑ b : Bool, p false y z a b e :=
    Finset.sum_congr rfl fun a _ ↦ hns.2.1 false false y z a e
  rw [h1, Finset.sum_comm, Finset.sum_comm (f := fun a b ↦ p x y z a b e)]
  exact Finset.sum_congr rfl fun b _ ↦ hns.2.2 false x y z b e

/-- Nonnegativity of `marginalE p` for a normalized nonnegative tripartite correlation. -/
theorem marginalE_nonneg {p : TripartiteCorrelation} (hp : IsTripartiteCorr p) (z e : Bool) :
    0 ≤ marginalE p z e :=
  Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hp.1 false false z a b e

/-- Normalization $\sum_e p_{\mathcal{E}}(e \mid z) = 1$ of `marginalE p`. -/
theorem marginalE_sum_eq_one {p : TripartiteCorrelation} (hp : IsTripartiteCorr p) (z : Bool) :
    ∑ e : Bool, marginalE p z e = 1 := by
  simp only [marginalE_apply]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  exact hp.2 false false z

/-- Under `IsNoSignaling3`, `marginalAB p` is bipartite no-signaling. -/
theorem isNoSignaling2_marginalAB (p : TripartiteCorrelation) (hns : IsNoSignaling3 p) :
    IsNoSignaling2 (marginalAB p) := by
  refine ⟨fun x y₁ y₂ a ↦ ?_, fun x₁ x₂ y b ↦ ?_⟩
  · simp only [marginalAB_apply]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun b e ↦ p x y₂ false a b e)]
    exact Finset.sum_congr rfl fun e _ ↦ hns.2.1 x y₁ y₂ false a e
  · simp only [marginalAB_apply]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a e ↦ p x₂ y false a b e)]
    exact Finset.sum_congr rfl fun e _ ↦ hns.2.2 x₁ x₂ y false b e

/-! ### CHSH functionals, local correlations, and CHSH bounds -/

/-- Bipartite CHSH winning probability
$\beta(\mathcal{A},\mathcal{B}) = \frac{1}{4}\sum_{x,y} p(a \oplus b = x y \mid x, y)$. -/
noncomputable def chshValue (p : BinaryBipartiteCorr) : ℝ :=
  (∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
    if xor a b = (x && y) then p x y a b else 0) / 4

/-- Definitional unfolding of `chshValue`. -/
lemma chshValue_def (p : BinaryBipartiteCorr) :
  chshValue p = (∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
      if xor a b = (x && y) then p x y a b else 0) / 4 := rfl

/-- Relabeled CHSH winning probability testing $a \oplus b = (x \oplus r_x)(y \oplus r_y) \oplus s$.
The eight choices of `(rx, ry, flip)` enumerate all eight facets of the $(2,2,2,2)$ CHSH polytope.
-/
noncomputable def chshRelab (rx ry flip : Bool) (p : BinaryBipartiteCorr) : ℝ :=
  (∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
    if xor a b = xor (xor x rx && xor y ry) flip then p x y a b else 0) / 4

/-- Definitional unfolding of `chshRelab`. -/
lemma chshRelab_def (rx ry flip : Bool) (p : BinaryBipartiteCorr) :
    chshRelab rx ry flip p =
      (∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
        if xor a b = xor (xor x rx && xor y ry) flip then p x y a b else 0) / 4 := rfl

/-- At `(false, false, false)`, `chshRelab` coincides with `chshValue`. -/
@[simp] theorem chshRelab_false_false_false (p : BinaryBipartiteCorr) :
    chshRelab false false false p = chshValue p := by
  simp [chshRelab_def, chshValue_def]

/-- CHSH functional for the $\mathcal{AB}$ marginal of a tripartite correlation. -/
noncomputable def chshAB (p : TripartiteCorrelation) : ℝ :=
  chshValue (marginalAB p)

/-- Definitional unfolding of `chshAB`. -/
lemma chshAB_def (p : TripartiteCorrelation) : chshAB p = chshValue (marginalAB p) := rfl

/-- CHSH functional for the $\mathcal{BE}$ marginal of a tripartite correlation. -/
noncomputable def chshBE (p : TripartiteCorrelation) : ℝ :=
  chshValue (marginalBE p)

/-- Definitional unfolding of `chshBE`. -/
lemma chshBE_def (p : TripartiteCorrelation) : chshBE p = chshValue (marginalBE p) := rfl

/-- Linearity of `chshValue` under affine combinations of bipartite correlations. -/
theorem chshValue_add_smul (c₁ c₂ : ℝ) (p₁ p₂ : BinaryBipartiteCorr) :
    chshValue (fun x y a b ↦ c₁ * p₁ x y a b + c₂ * p₂ x y a b) =
      c₁ * chshValue p₁ + c₂ * chshValue p₂ := by
  simp only [chshValue_def]
  have hterm : ∀ x y a b : Bool,
      (if xor a b = (x && y) then c₁ * p₁ x y a b + c₂ * p₂ x y a b else 0) =
        c₁ * (if xor a b = (x && y) then p₁ x y a b else 0) +
        c₂ * (if xor a b = (x && y) then p₂ x y a b else 0) := by
    intro x y a b; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Every valid bipartite correlation satisfies $0 \le \beta(p) \le \beta_{NS} = 1$. -/
theorem chshValue_bounds {p : BinaryBipartiteCorr} (hp : IsBipartiteCorr p) :
    0 ≤ chshValue p ∧ chshValue p ≤ 1 := by
  rw [chshValue_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_) (by norm_num), ?_⟩
  · split_ifs
    · exact hp.1 x y a b
    · exact le_rfl
  · rw [div_le_one (by norm_num)]
    calc ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
          (if xor a b = (x && y) then p x y a b else 0)
        ≤ ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool, p x y a b := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact hp.1 x y a b
      _ = 4 := by simp_rw [hp.2]; simp; norm_num

/-- Deterministic local bipartite strategy producing $a = f_A(x)$ and $b = f_B(y)$ encoded by
`(fa0, fa1, fb0, fb1)`. -/
noncomputable def detBipartiteCorr (fa0 fa1 fb0 fb1 : Bool) : BinaryBipartiteCorr :=
  fun x y a b ↦
    if a = (if x then fa1 else fa0) ∧ b = (if y then fb1 else fb0) then 1 else 0

/-- Definitional unfolding of `detBipartiteCorr`. -/
lemma detBipartiteCorr_def (fa0 fa1 fb0 fb1 : Bool) :
    detBipartiteCorr fa0 fa1 fb0 fb1 = fun x y a b ↦
      if a = (if x then fa1 else fa0) ∧ b = (if y then fb1 else fb0) then 1 else 0 := rfl

/-- Pointwise evaluation of `detBipartiteCorr`. -/
@[simp] lemma detBipartiteCorr_apply (fa0 fa1 fb0 fb1 x y a b : Bool) :
    detBipartiteCorr fa0 fa1 fb0 fb1 x y a b =
      if a = (if x then fa1 else fa0) ∧ b = (if y then fb1 else fb0) then 1 else 0 := rfl

/-- Every deterministic local bipartite strategy is a normalized nonnegative no-signaling
correlation. -/
theorem isBipartiteCorr_detBipartiteCorr (fa0 fa1 fb0 fb1 : Bool) :
    IsBipartiteCorr (detBipartiteCorr fa0 fa1 fb0 fb1) := by
  refine ⟨fun x y a b ↦ by simp only [detBipartiteCorr_apply]; split_ifs <;> norm_num,
    fun x y ↦ ?_⟩
  rw [Finset.sum_eq_single (if x then fa1 else fa0)
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [detBipartiteCorr_apply, ha]) (by simp),
    Finset.sum_eq_single (if y then fb1 else fb0)
    (fun b _ hb ↦ by simp [detBipartiteCorr_apply, hb]) (by simp)]
  simp [detBipartiteCorr_apply]

/-- Every deterministic local bipartite strategy satisfies all eight CHSH inequalities
$\le \beta_L = 3/4$. -/
theorem chshRelab_detBipartiteCorr_le_localBound (rx ry flip fa0 fa1 fb0 fb1 : Bool) :
    chshRelab rx ry flip (detBipartiteCorr fa0 fa1 fb0 fb1) ≤ localBound := by
  rw [chshRelab_def, localBound_def]
  cases rx <;> cases ry <;> cases flip <;>
    cases fa0 <;> cases fa1 <;> cases fb0 <;> cases fb1 <;>
    simp only [Fintype.sum_bool, detBipartiteCorr_apply] <;> norm_num

/-- A bipartite correlation is classical local (admits a local hidden-variable model) if it is a
convex combination of the $16$ deterministic local strategies `detBipartiteCorr`. -/
def IsLocalBipartiteCorr (p : BinaryBipartiteCorr) : Prop :=
  ∃ w : (Bool × Bool) × (Bool × Bool) → ℝ,
    (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
    ∀ x y a b, p x y a b = ∑ s, w s * detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2 x y a b

/-- Definitional unfolding of `IsLocalBipartiteCorr`. -/
lemma isLocalBipartiteCorr_def (p : BinaryBipartiteCorr) :
    IsLocalBipartiteCorr p =
      (∃ w : (Bool × Bool) × (Bool × Bool) → ℝ,
        (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
        ∀ x y a b, p x y a b = ∑ s, w s * detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2 x y a b) := rfl

/-- Characterization of `IsLocalBipartiteCorr`. -/
@[simp] theorem isLocalBipartiteCorr_iff (p : BinaryBipartiteCorr) :
    IsLocalBipartiteCorr p ↔
      ∃ w : (Bool × Bool) × (Bool × Bool) → ℝ,
        (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
        ∀ x y a b, p x y a b = ∑ s, w s * detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2 x y a b :=
  Iff.rfl

/-- Every classical local bipartite correlation is normalized and nonnegative. -/
theorem isBipartiteCorr_of_isLocalBipartiteCorr {p : BinaryBipartiteCorr}
    (hloc : IsLocalBipartiteCorr p) : IsBipartiteCorr p := by
  rcases hloc with ⟨w, hw0, hw1, hp⟩
  refine ⟨fun x y a b ↦ ?_, fun x y ↦ ?_⟩
  · rw [hp x y a b]
    exact Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hw0 s) ((isBipartiteCorr_detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2).1 x y a b)
  · simp_rw [hp x y]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hinner : ∀ s : (Bool × Bool) × (Bool × Bool),
        (∑ a : Bool, ∑ b : Bool,
          w s * detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2 x y a b) = w s := fun s ↦ by
      simp_rw [← Finset.mul_sum]
      rw [(isBipartiteCorr_detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2).2 x y, mul_one]
    simp_rw [hinner]
    exact hw1

/-- **Bell–CHSH local inequality** across all eight CHSH relabelings: every classical local
bipartite correlation satisfies $\beta_{\mathrm{relab}}(p) \le \beta_L = 3/4$. -/
theorem chshRelab_le_localBound {p : BinaryBipartiteCorr} (hloc : IsLocalBipartiteCorr p)
    (rx ry flip : Bool) : chshRelab rx ry flip p ≤ localBound := by
  rcases hloc with ⟨w, hw0, hw1, hp⟩
  have hexpand : chshRelab rx ry flip p =
      ∑ s : (Bool × Bool) × (Bool × Bool),
        w s * chshRelab rx ry flip (detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2) := by
    have hite : ∀ (x y a b : Bool),
        (if xor a b = xor (xor x rx && xor y ry) flip then p x y a b else 0) =
        ∑ s : (Bool × Bool) × (Bool × Bool),
          w s * (if xor a b = xor (xor x rx && xor y ry) flip then
            detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2 x y a b else 0) := by
      intro x y a b; rw [hp x y a b]; split_ifs <;> [rfl; simp]
    rw [chshRelab_def]
    simp_rw [hite, chshRelab_def, mul_div_assoc']
    rw [← Finset.sum_div]
    congr 1
    conv_lhs =>
      arg 2; ext x; arg 2; ext y; arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  rw [hexpand]
  calc ∑ s, w s * chshRelab rx ry flip (detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2)
      ≤ ∑ s, w s * localBound :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left
            (chshRelab_detBipartiteCorr_le_localBound rx ry flip s.1.1 s.1.2 s.2.1 s.2.2) (hw0 s)
    _ = (∑ s, w s) * localBound := (Finset.sum_mul _ _ _).symm
    _ = localBound := by rw [hw1, one_mul]

/-- **CHSH local bound** (`\label{eq:chsh}`, `main.tex:142-144`): every classical local bipartite
correlation satisfies $\beta(\mathcal{A}, \mathcal{B}) \le \beta_L = 3/4$. -/
theorem chshValue_le_localBound {p : BinaryBipartiteCorr} (hloc : IsLocalBipartiteCorr p) :
    chshValue p ≤ localBound := by
  rw [← chshRelab_false_false_false]; exact chshRelab_le_localBound hloc false false false

/-- Deterministic local tripartite strategy encoded by `(fa0, fa1, fb0, fb1, fe0, fe1)`. -/
noncomputable def detTripartiteCorr (fa0 fa1 fb0 fb1 fe0 fe1 : Bool) : TripartiteCorrelation :=
  fun x y z a b e ↦
    if a = (if x then fa1 else fa0) ∧ b = (if y then fb1 else fb0) ∧
      e = (if z then fe1 else fe0) then 1 else 0

/-- Definitional unfolding of `detTripartiteCorr`. -/
lemma detTripartiteCorr_def (fa0 fa1 fb0 fb1 fe0 fe1 : Bool) :
    detTripartiteCorr fa0 fa1 fb0 fb1 fe0 fe1 = fun x y z a b e ↦
      if a = (if x then fa1 else fa0) ∧ b = (if y then fb1 else fb0) ∧
        e = (if z then fe1 else fe0) then 1 else 0 := rfl

/-- Pointwise evaluation of `detTripartiteCorr`. -/
@[simp] lemma detTripartiteCorr_apply (fa0 fa1 fb0 fb1 fe0 fe1 x y z a b e : Bool) :
    detTripartiteCorr fa0 fa1 fb0 fb1 fe0 fe1 x y z a b e =
      if a = (if x then fa1 else fa0) ∧ b = (if y then fb1 else fb0) ∧
        e = (if z then fe1 else fe0) then 1 else 0 := rfl

/-- A tripartite correlation is classical local if it is a convex combination of the $64$
deterministic local tripartite strategies `detTripartiteCorr`. -/
def IsLocalTripartiteCorr (p : TripartiteCorrelation) : Prop :=
  ∃ w : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) → ℝ,
    (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
    ∀ x y z a b e, p x y z a b e =
      ∑ s, w s * detTripartiteCorr s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 x y z a b e

/-- Definitional unfolding of `IsLocalTripartiteCorr`. -/
lemma isLocalTripartiteCorr_def (p : TripartiteCorrelation) :
    IsLocalTripartiteCorr p =
      (∃ w : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) → ℝ,
        (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
        ∀ x y z a b e, p x y z a b e =
          ∑ s, w s * detTripartiteCorr s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 x y z a b e) :=
  rfl

/-- Characterization of `IsLocalTripartiteCorr`. -/
@[simp] theorem isLocalTripartiteCorr_iff (p : TripartiteCorrelation) :
    IsLocalTripartiteCorr p ↔
      ∃ w : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) → ℝ,
        (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
        ∀ x y z a b e, p x y z a b e =
          ∑ s, w s * detTripartiteCorr s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 x y z a b e :=
  Iff.rfl

/-- Every classical local tripartite correlation is normalized and nonnegative. -/
theorem isTripartiteCorr_of_isLocalTripartiteCorr {p : TripartiteCorrelation}
    (hloc : IsLocalTripartiteCorr p) : IsTripartiteCorr p := by
  rcases hloc with ⟨w, hw0, hw1, hp⟩
  have hdet : ∀ s : (Bool × Bool) × (Bool × Bool) × (Bool × Bool),
      IsTripartiteCorr (detTripartiteCorr s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2) := by
    rintro ⟨⟨fa0, fa1⟩, ⟨fb0, fb1⟩, ⟨fe0, fe1⟩⟩
    refine ⟨fun x y z a b e ↦ by simp only [detTripartiteCorr_apply]; split_ifs <;> norm_num,
      fun x y z ↦ ?_⟩
    rw [Finset.sum_eq_single (if x then fa1 else fa0)
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun e _ ↦ by
        simp [detTripartiteCorr_apply, ha]) (by simp),
      Finset.sum_eq_single (if y then fb1 else fb0)
      (fun b _ hb ↦ Finset.sum_eq_zero fun e _ ↦ by simp [detTripartiteCorr_apply, hb]) (by simp),
      Finset.sum_eq_single (if z then fe1 else fe0)
      (fun e _ he ↦ by simp [detTripartiteCorr_apply, he]) (by simp)]
    simp [detTripartiteCorr_apply]
  refine ⟨fun x y z a b e ↦ ?_, fun x y z ↦ ?_⟩
  · rw [hp x y z a b e]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hw0 s) ((hdet s).1 x y z a b e)
  · simp_rw [hp x y z]
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hdet _).2 x y z, mul_one]
    exact hw1

/-! ### Canonical bipartite and tripartite correlation families -/

/-- Bipartite Popescu–Rohrlich box $p_{\mathrm{PR}}(a, b \mid x, y) = \frac{1}{2}\delta_{a\oplus b,
xy}$. -/
noncomputable def prBox2 : BinaryBipartiteCorr :=
  fun x y a b ↦ if xor a b = (x && y) then 1 / 2 else 0

/-- Definitional unfolding of `prBox2`. -/
lemma prBox2_def : prBox2 = fun x y a b ↦ if xor a b = (x && y) then 1 / 2 else 0 := rfl

/-- Pointwise evaluation of `prBox2`. -/
@[simp] lemma prBox2_apply (x y a b : Bool) :
    prBox2 x y a b = if xor a b = (x && y) then 1 / 2 else 0 := rfl

/-- Bipartite white noise correlation $p_W(a, b \mid x, y) = 1/4$. -/
noncomputable def whiteNoise2 : BinaryBipartiteCorr := fun _ _ _ _ ↦ 1 / 4

/-- Definitional unfolding of `whiteNoise2`. -/
lemma whiteNoise2_def : whiteNoise2 = fun _ _ _ _ ↦ (1 / 4 : ℝ) := rfl

/-- Pointwise evaluation of `whiteNoise2`. -/
@[simp] lemma whiteNoise2_apply (x y a b : Bool) : whiteNoise2 x y a b = 1 / 4 := rfl

/-- One-parameter bipartite isotropic correlation
$\alpha \mathrm{PR}_{\mathcal{A}\mathcal{B}} + (1 - \alpha) W_{\mathcal{A}\mathcal{B}}$. -/
noncomputable def isotropicBox2 (α : ℝ) : BinaryBipartiteCorr :=
  fun x y a b ↦ α * prBox2 x y a b + (1 - α) * whiteNoise2 x y a b

/-- Definitional unfolding of `isotropicBox2`. -/
lemma isotropicBox2_def (α : ℝ) :
    isotropicBox2 α = fun x y a b ↦ α * prBox2 x y a b + (1 - α) * whiteNoise2 x y a b := rfl

/-- Pointwise evaluation of `isotropicBox2`. -/
@[simp] lemma isotropicBox2_apply (α : ℝ) (x y a b : Bool) :
    isotropicBox2 α x y a b = α * prBox2 x y a b + (1 - α) * whiteNoise2 x y a b := rfl

/-- Two-parameter tripartite slice correlation
$p(a, b, e \mid x, y, z) = \alpha \frac{1}{4}\delta_{a\oplus b, xy}
+ \gamma \frac{1}{4}\delta_{e\oplus b, zy} + (1 - \alpha - \gamma)\frac{1}{8}$. -/
noncomputable def isotropicBox3 (α γ : ℝ) : TripartiteCorrelation :=
  fun x y z a b e ↦
    α * (if xor a b = (x && y) then 1 / 4 else 0) +
      γ * (if xor e b = (z && y) then 1 / 4 else 0) +
      (1 - α - γ) * (1 / 8)

/-- Definitional unfolding of `isotropicBox3`. -/
lemma isotropicBox3_def (α γ : ℝ) :
    isotropicBox3 α γ = fun x y z a b e ↦
      α * (if xor a b = (x && y) then 1 / 4 else 0) +
        γ * (if xor e b = (z && y) then 1 / 4 else 0) +
        (1 - α - γ) * (1 / 8) := rfl

/-- Pointwise evaluation of `isotropicBox3`. -/
@[simp] lemma isotropicBox3_apply (α γ : ℝ) (x y z a b e : Bool) :
    isotropicBox3 α γ x y z a b e =
      α * (if xor a b = (x && y) then 1 / 4 else 0) +
        γ * (if xor e b = (z && y) then 1 / 4 else 0) +
        (1 - α - γ) * (1 / 8) := rfl

/-- Tripartite GHZ-like nonlocal correlation $p(a, b, e \mid x, y, z) =
\frac{1}{4}\delta_{a\oplus b\oplus e, xy \oplus zy}$. -/
noncomputable def ghzPR3 : TripartiteCorrelation :=
  fun x y z a b e ↦ if xor (xor a b) e = xor (x && y) (z && y) then 1 / 4 else 0

/-- Definitional unfolding of `ghzPR3`. -/
lemma ghzPR3_def :
    ghzPR3 = fun x y z a b e ↦
      if xor (xor a b) e = xor (x && y) (z && y) then 1 / 4 else 0 := rfl

/-- Pointwise evaluation of `ghzPR3`. -/
@[simp] lemma ghzPR3_apply (x y z a b e : Bool) :
    ghzPR3 x y z a b e = if xor (xor a b) e = xor (x && y) (z && y) then 1 / 4 else 0 := rfl

/-- Additional symmetric classical local correlation
$p_{\mathrm{extra}}(a, b, e \mid x, y, z)$, equal to $1/4 \cdot \delta_{a, e}$ when $x = z$ and
$1/8$ when $x \ne z$. -/
noncomputable def extraBox3 : TripartiteCorrelation :=
  fun x _ z a _ e ↦ if x = z then (if a = e then 1 / 4 else 0) else 1 / 8

/-- Definitional unfolding of `extraBox3`. -/
lemma extraBox3_def :
    extraBox3 = fun x _ z a _ e ↦ if x = z then (if a = e then 1 / 4 else 0) else 1 / 8 := rfl

/-- Pointwise evaluation of `extraBox3`. -/
@[simp] lemma extraBox3_apply (x y z a b e : Bool) :
    extraBox3 x y z a b e = if x = z then (if a = e then 1 / 4 else 0) else 1 / 8 := rfl

/-- Three-parameter symmetric tripartite family extending `isotropicBox3` with `extraBox3`. -/
noncomputable def slice3D (α γ lam : ℝ) : TripartiteCorrelation :=
  fun x y z a b e ↦
    α * (if xor a b = (x && y) then 1 / 4 else 0) +
      γ * (if xor e b = (z && y) then 1 / 4 else 0) +
      lam * extraBox3 x y z a b e +
      (1 - α - γ - lam) * (1 / 8)

/-- Definitional unfolding of `slice3D`. -/
lemma slice3D_def (α γ lam : ℝ) :
    slice3D α γ lam = fun x y z a b e ↦
      α * (if xor a b = (x && y) then 1 / 4 else 0) +
        γ * (if xor e b = (z && y) then 1 / 4 else 0) +
        lam * extraBox3 x y z a b e +
        (1 - α - γ - lam) * (1 / 8) := rfl

/-- Pointwise evaluation of `slice3D`. -/
@[simp] lemma slice3D_apply (α γ lam : ℝ) (x y z a b e : Bool) :
    slice3D α γ lam x y z a b e =
      α * (if xor a b = (x && y) then 1 / 4 else 0) +
        γ * (if xor e b = (z && y) then 1 / 4 else 0) +
        lam * extraBox3 x y z a b e +
        (1 - α - γ - lam) * (1 / 8) := rfl

/-- At `lam = 0`, `slice3D` coincides with the two-parameter slice `isotropicBox3`. -/
@[simp] theorem slice3D_zero (α γ : ℝ) : slice3D α γ 0 = isotropicBox3 α γ := by
  ext x y z a b e; simp [slice3D_apply, isotropicBox3_apply]

/-! ### CHSH evaluations, validity, and no-signaling properties -/

/-- CHSH winning probability of `prBox2` equals $1$. -/
@[simp] theorem chshValue_prBox2 : chshValue prBox2 = 1 := by
  rw [chshValue_def]; simp only [Fintype.sum_bool, prBox2_apply]; norm_num

/-- CHSH winning probability of `whiteNoise2` equals $1/2$. -/
@[simp] theorem chshValue_whiteNoise2 : chshValue whiteNoise2 = 1 / 2 := by
  rw [chshValue_def]; simp only [Fintype.sum_bool, whiteNoise2_apply]; norm_num

/-- CHSH winning probability of `isotropicBox2 α` equals $(1 + \alpha)/2$. -/
@[simp] theorem chshValue_isotropicBox2 (α : ℝ) : chshValue (isotropicBox2 α) = (1 + α) / 2 := by
  rw [isotropicBox2_def, chshValue_add_smul, chshValue_prBox2, chshValue_whiteNoise2]; ring

/-- `prBox2` is a normalized nonnegative bipartite correlation. -/
theorem isBipartiteCorr_prBox2 : IsBipartiteCorr prBox2 := by
  refine ⟨fun x y a b ↦ by cases x <;> cases y <;> cases a <;> cases b <;> norm_num,
    fun x y ↦ by
      cases x <;> cases y <;> simp only [Fintype.sum_bool, prBox2_apply] <;> norm_num⟩

/-- `prBox2` satisfies bipartite no-signaling. -/
theorem isNoSignaling2_prBox2 : IsNoSignaling2 prBox2 := by
  refine ⟨fun x y₁ y₂ a ↦ ?_, fun x₁ x₂ y b ↦ ?_⟩
  · cases x <;> cases y₁ <;> cases y₂ <;> cases a <;> simp
  · cases x₁ <;> cases x₂ <;> cases y <;> cases b <;> simp

/-- `whiteNoise2` is a normalized nonnegative bipartite correlation. -/
theorem isBipartiteCorr_whiteNoise2 : IsBipartiteCorr whiteNoise2 := by
  refine ⟨fun _ _ _ _ ↦ by norm_num, fun _ _ ↦ by simp; norm_num⟩

/-- `isotropicBox2 α` is normalized and nonnegative whenever $0 \le \alpha \le 1$. -/
theorem isBipartiteCorr_isotropicBox2 {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsBipartiteCorr (isotropicBox2 α) := by
  refine ⟨fun x y a b ↦ ?_, fun x y ↦ ?_⟩
  · rw [isotropicBox2_apply]
    exact add_nonneg (mul_nonneg h0 (isBipartiteCorr_prBox2.1 x y a b))
      (mul_nonneg (sub_nonneg.mpr h1) (isBipartiteCorr_whiteNoise2.1 x y a b))
  · simp only [isotropicBox2_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [isBipartiteCorr_prBox2.2 x y, isBipartiteCorr_whiteNoise2.2 x y]; ring

/-- `extraBox3` is classical local (`IsLocalTripartiteCorr`). -/
theorem isLocalTripartiteCorr_extraBox3 : IsLocalTripartiteCorr extraBox3 := by
  refine ⟨fun s ↦ if s.1.1 = s.2.2.1 ∧ s.1.2 = s.2.2.2 ∧ s.2.1.1 = s.2.1.2 then 1 / 8 else 0,
    fun s ↦ by dsimp only; split_ifs <;> norm_num,
    by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num,
    fun x y z a b e ↦ ?_⟩
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases e <;>
    (simp only [Fintype.sum_prod_type, Fintype.sum_bool, detTripartiteCorr_apply, extraBox3_apply];
      norm_num)

/-- `extraBox3` is a normalized nonnegative tripartite correlation. -/
theorem isTripartiteCorr_extraBox3 : IsTripartiteCorr extraBox3 :=
  isTripartiteCorr_of_isLocalTripartiteCorr isLocalTripartiteCorr_extraBox3

/-- `extraBox3` satisfies tripartite no-signaling `IsNoSignaling3`. -/
theorem isNoSignaling3_extraBox3 : IsNoSignaling3 extraBox3 := by
  refine ⟨fun x y z₁ z₂ a b ↦ ?_, fun x y₁ y₂ z a e ↦ ?_, fun x₁ x₂ y z b e ↦ ?_⟩ <;>
    simp only [Fintype.sum_bool, extraBox3_apply]
  · cases x <;> cases z₁ <;> cases z₂ <;> cases a <;> norm_num
  · cases x₁ <;> cases x₂ <;> cases z <;> cases e <;> norm_num

/-- `ghzPR3` is a normalized nonnegative tripartite correlation. -/
theorem isTripartiteCorr_ghzPR3 : IsTripartiteCorr ghzPR3 := by
  refine ⟨fun x y z a b e ↦ by
      cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases e <;> norm_num,
    fun x y z ↦ by
      cases x <;> cases y <;> cases z <;> simp [ghzPR3_apply] <;> norm_num⟩

/-- `ghzPR3` satisfies tripartite no-signaling `IsNoSignaling3`. -/
theorem isNoSignaling3_ghzPR3 : IsNoSignaling3 ghzPR3 := by
  refine ⟨fun x y z₁ z₂ a b ↦ ?_, fun x y₁ y₂ z a e ↦ ?_, fun x₁ x₂ y z b e ↦ ?_⟩ <;>
    simp only [Fintype.sum_bool, ghzPR3_apply]
  · cases x <;> cases y <;> cases z₁ <;> cases z₂ <;> cases a <;> cases b <;> norm_num
  · cases x <;> cases y₁ <;> cases y₂ <;> cases z <;> cases a <;> cases e <;> norm_num
  · cases x₁ <;> cases x₂ <;> cases y <;> cases z <;> cases b <;> cases e <;> norm_num

/-- `slice3D α γ lam` is normalized and nonnegative whenever $\alpha, \gamma, \lambda \ge 0$ and
$\alpha + \gamma + \lambda \le 1$. -/
theorem isTripartiteCorr_slice3D {α γ lam : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hl : 0 ≤ lam)
    (hsum : α + γ + lam ≤ 1) : IsTripartiteCorr (slice3D α γ lam) := by
  refine ⟨fun x y z a b e ↦ ?_, fun x y z ↦ ?_⟩
  · rw [slice3D_apply]
    have ht1 : 0 ≤ (if xor a b = (x && y) then (1 / 4 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have ht2 : 0 ≤ (if xor e b = (z && y) then (1 / 4 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hα ht1) (mul_nonneg hγ ht2))
      (mul_nonneg hl (isTripartiteCorr_extraBox3.1 x y z a b e)))
      (mul_nonneg (by linarith) (by norm_num))
  · simp only [slice3D_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
        (if xor a b = (x && y) then (1 / 4 : ℝ) else 0)) = 1 := by
      cases x <;> cases y <;> simp <;> norm_num
    have h2 : (∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
        (if xor e b = (z && y) then (1 / 4 : ℝ) else 0)) = 1 := by
      cases y <;> cases z <;> simp <;> norm_num
    have h4 : (∑ _a : Bool, ∑ _b : Bool, ∑ _e : Bool, (1 / 8 : ℝ)) = 1 := by
      simp; norm_num
    rw [h1, h2, isTripartiteCorr_extraBox3.2 x y z, h4]; ring

/-- `isotropicBox3 α γ` is normalized and nonnegative whenever $\alpha, \gamma \ge 0$ and
$\alpha + \gamma \le 1$. -/
theorem isTripartiteCorr_isotropicBox3 {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) : IsTripartiteCorr (isotropicBox3 α γ) := by
  rw [← slice3D_zero]; exact isTripartiteCorr_slice3D hα hγ le_rfl (by linarith)

/-- Tripartite white noise `isotropicBox3 0 0` is classical local (`IsLocalTripartiteCorr`). -/
theorem isLocalTripartiteCorr_whiteNoise3 : IsLocalTripartiteCorr (isotropicBox3 0 0) := by
  refine ⟨fun _ ↦ 1 / 64, fun _ ↦ by norm_num,
    by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num,
    fun x y z a b e ↦ ?_⟩
  have hdet_sum : (∑ s : (Bool × Bool) × (Bool × Bool) × (Bool × Bool),
      detTripartiteCorr s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 x y z a b e) = 8 := by
    cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases e <;>
      (simp only [Fintype.sum_prod_type, Fintype.sum_bool, detTripartiteCorr_apply]; norm_num)
  rw [← Finset.mul_sum, hdet_sum, isotropicBox3_apply]
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases e <;> norm_num

/-- `slice3D α γ lam` satisfies tripartite no-signaling `IsNoSignaling3` for all parameters. -/
theorem isNoSignaling3_slice3D (α γ lam : ℝ) : IsNoSignaling3 (slice3D α γ lam) := by
  have h2 : ∀ x y z₁ z₂ a b : Bool,
      (∑ e : Bool, (if xor e b = (z₁ && y) then (1 / 4 : ℝ) else 0)) =
        ∑ e : Bool, (if xor e b = (z₂ && y) then (1 / 4 : ℝ) else 0) := fun _ y z₁ z₂ _ b ↦ by
    cases y <;> cases z₁ <;> cases z₂ <;> cases b <;> simp
  refine ⟨fun x y z₁ z₂ a b ↦ ?_, fun x y₁ y₂ z a e ↦ ?_, fun x₁ x₂ y z b e ↦ ?_⟩
  · simp only [slice3D_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h2 x y z₁ z₂ a b, isNoSignaling3_extraBox3.1 x y z₁ z₂ a b]
  · simp only [slice3D_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha : (∑ b : Bool, (if xor a b = (x && y₁) then (1 / 4 : ℝ) else 0)) =
        ∑ b : Bool, (if xor a b = (x && y₂) then (1 / 4 : ℝ) else 0) := by
      cases x <;> cases y₁ <;> cases y₂ <;> cases a <;> simp
    have he : (∑ b : Bool, (if xor e b = (z && y₁) then (1 / 4 : ℝ) else 0)) =
        ∑ b : Bool, (if xor e b = (z && y₂) then (1 / 4 : ℝ) else 0) := by
      cases y₁ <;> cases y₂ <;> cases z <;> cases e <;> simp
    rw [ha, he, isNoSignaling3_extraBox3.2.1 x y₁ y₂ z a e]
  · simp only [slice3D_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha : (∑ a : Bool, (if xor a b = (x₁ && y) then (1 / 4 : ℝ) else 0)) =
        ∑ a : Bool, (if xor a b = (x₂ && y) then (1 / 4 : ℝ) else 0) := by
      cases x₁ <;> cases x₂ <;> cases y <;> cases b <;> simp
    rw [ha, isNoSignaling3_extraBox3.2.2 x₁ x₂ y z b e]

/-- `isotropicBox3 α γ` satisfies tripartite no-signaling `IsNoSignaling3`. -/
theorem isNoSignaling3_isotropicBox3 (α γ : ℝ) : IsNoSignaling3 (isotropicBox3 α γ) := by
  rw [← slice3D_zero]; exact isNoSignaling3_slice3D α γ 0

/-- The $\mathcal{AB}$ marginal of `slice3D α γ lam` equals `isotropicBox2 α`. -/
@[simp] theorem marginalAB_slice3D (α γ lam : ℝ) :
    marginalAB (slice3D α γ lam) = isotropicBox2 α := by
  ext x y a b
  rw [marginalAB_apply, isotropicBox2_apply, prBox2_apply, whiteNoise2_apply]
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [slice3D_apply, extraBox3_apply] <;> ring

/-- The $\mathcal{BE}$ marginal of `slice3D α γ lam` equals `isotropicBox2 γ`. -/
@[simp] theorem marginalBE_slice3D (α γ lam : ℝ) :
    marginalBE (slice3D α γ lam) = isotropicBox2 γ := by
  ext y z b e
  rw [marginalBE_apply, isotropicBox2_apply, prBox2_apply, whiteNoise2_apply]
  cases y <;> cases z <;> cases b <;> cases e <;>
    simp [slice3D_apply, extraBox3_apply, Bool.xor_comm, Bool.and_comm] <;> ring

/-- The $\mathcal{AB}$ CHSH value of `slice3D α γ lam` equals $(1 + \alpha)/2$. -/
@[simp] theorem chshAB_slice3D (α γ lam : ℝ) : chshAB (slice3D α γ lam) = (1 + α) / 2 := by
  rw [chshAB_def, marginalAB_slice3D, chshValue_isotropicBox2]

/-- The $\mathcal{BE}$ CHSH value of `slice3D α γ lam` equals $(1 + \gamma)/2$. -/
@[simp] theorem chshBE_slice3D (α γ lam : ℝ) : chshBE (slice3D α γ lam) = (1 + γ) / 2 := by
  rw [chshBE_def, marginalBE_slice3D, chshValue_isotropicBox2]

/-- The $\mathcal{AB}$ CHSH value on the two-parameter slice `isotropicBox3 α γ` equals
$(1 + \alpha)/2$. -/
@[simp] theorem chshAB_isotropicBox3 (α γ : ℝ) :
    chshAB (isotropicBox3 α γ) = (1 + α) / 2 := by
  rw [← slice3D_zero]; exact chshAB_slice3D α γ 0

/-- The $\mathcal{BE}$ CHSH value on the two-parameter slice `isotropicBox3 α γ` equals
$(1 + \gamma)/2$. -/
@[simp] theorem chshBE_isotropicBox3 (α γ : ℝ) :
    chshBE (isotropicBox3 α γ) = (1 + γ) / 2 := by
  rw [← slice3D_zero]; exact chshBE_slice3D α γ 0

/-! ### Linear no-signaling monogamy (`eq:monogamy_ns`) and PR-box factorization -/

/-- No-signaling linear CHSH monogamy upper bound $f_{NS}^M(\beta) = 3/2 - \beta$. -/
noncomputable def nsMonogamyBound (b : ℝ) : ℝ := 3 / 2 - b

/-- Definitional unfolding of `nsMonogamyBound`. -/
lemma nsMonogamyBound_def (b : ℝ) : nsMonogamyBound b = 3 / 2 - b := rfl

/-- **Linear no-signaling CHSH monogamy** (`\label{eq:monogamy_ns}`, `main.tex:158-161`):
every normalized nonnegative tripartite no-signaling correlation satisfies
$\beta(\mathcal{B}, \mathcal{E}) \le \frac{3}{2} - \beta(\mathcal{A}, \mathcal{B})$. -/
theorem chshBE_le_nsMonogamyBound {p : TripartiteCorrelation} (hp : IsTripartiteCorr p)
    (hns : IsNoSignaling3 p) : chshBE p ≤ nsMonogamyBound (chshAB p) := by
  rw [nsMonogamyBound_def, chshAB_def, chshBE_def, chshValue_def, chshValue_def]
  let wab (x y : Bool) : ℝ :=
    ∑ a : Bool, ∑ b : Bool, if xor a b = (x && y) then marginalAB p x y a b else 0
  let wbe (y z : Bool) : ℝ :=
    ∑ b : Bool, ∑ e : Bool, if xor e b = (z && y) then marginalBE p y z b e else 0
  let dae (x z : Bool) : ℝ :=
    ∑ a : Bool, ∑ e : Bool, if a ≠ e then marginalAE p x z a e else 0
  have hbe_eq : ∀ x y z : Bool,
      wbe y z = ∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
        if xor e b = (z && y) then p x y z a b e else 0 := by
    intro x y z
    simp only [wbe, marginalBE_eq_sum_x p hns x y z, Fintype.sum_bool]
    split_ifs <;> ring
  have hae_eq : ∀ x y z : Bool,
      dae x z = ∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
        if a ≠ e then p x y z a b e else 0 := by
    intro x y z
    simp only [dae, marginalAE_eq_sum_y p hns x y z, Fintype.sum_bool]
    split_ifs <;> ring
  have hpair0 : ∀ x y z : Bool, xor x z && y = false →
      wab x y + wbe y z ≤ 2 - dae x z := by
    intro x y z hxz
    have hab : wab x y = ∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
        if xor a b = (x && y) then p x y z a b e else 0 := by
      simp only [wab, marginalAB_eq_sum_z p hns x y z]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp
    have hnorm := hp.2 x y z
    suffices hsum : wab x y + wbe y z + dae x z ≤ 2 * (∑ a, ∑ b, ∑ e, p x y z a b e) by
      linarith
    rw [hab, hbe_eq x y z, hae_eq x y z, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hpnn := hp.1 x y z a b e
    cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases e <;>
      simp at hxz ⊢ <;> linarith
  have hpair1 : ∀ x y z : Bool, xor x z && y = true →
      wab x y + wbe y z ≤ 1 + dae x z := by
    intro x y z hxz
    have hab : wab x y = ∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
        if xor a b = (x && y) then p x y z a b e else 0 := by
      simp only [wab, marginalAB_eq_sum_z p hns x y z]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp
    have hnorm := hp.2 x y z
    suffices hsum : wab x y + wbe y z ≤ (∑ a, ∑ b, ∑ e, p x y z a b e) + dae x z by
      linarith
    rw [hab, hbe_eq x y z, hae_eq x y z, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hpnn := hp.1 x y z a b e
    cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases e <;>
      simp at hxz ⊢ <;> linarith
  have h001 := hpair0 false false true rfl
  have h011 := hpair1 false true true rfl
  have h100 := hpair0 true false false rfl
  have h110 := hpair1 true true false rfl
  have hab_sum : (∑ x : Bool, ∑ y : Bool, wab x y) =
      wab false false + wab false true + wab true false + wab true true := by
    simp only [Fintype.sum_bool]; ring
  have hbe_sum : (∑ y : Bool, ∑ z : Bool, wbe y z) =
      wbe false true + wbe true true + wbe false false + wbe true false := by
    simp only [Fintype.sum_bool]; ring
  change (∑ y : Bool, ∑ z : Bool, wbe y z) / 4 ≤ 3 / 2 - (∑ x : Bool, ∑ y : Bool, wab x y) / 4
  linarith

/-- **Extremality / factorization of the PR-box under no-signaling** (`main.tex:161, 552`,
`\label{ap:lemma3}`): if $\mathcal{A}$ and $\mathcal{B}$ achieve the maximal CHSH value
$\beta(\mathcal{A}, \mathcal{B}) = 1$, then $p$ factorizes as
$\mathrm{PR}_{\mathcal{AB}} \otimes p_{\mathcal{E}}$. -/
theorem prBox_factorization_of_chshAB_eq_nsBound {p : TripartiteCorrelation}
    (hp : IsTripartiteCorr p) (hns : IsNoSignaling3 p) (hmax : chshAB p = nsBound)
    (x y z a b e : Bool) :
    p x y z a b e = prBox2 x y a b * marginalE p z e := by
  have hzero : ∀ x' y' z' a' b' e' : Bool, xor a' b' ≠ (x' && y') → p x' y' z' a' b' e' = 0 := by
    intro x' y' z' a' b' e' hneq
    by_contra hpos_ne
    have hpos : 0 < p x' y' z' a' b' e' := lt_of_le_of_ne (hp.1 x' y' z' a' b' e') (Ne.symm hpos_ne)
    have hm_pos : 0 < marginalAB p x' y' a' b' := by
      rw [marginalAB_eq_sum_z p hns x' y' z' a' b']
      cases e'
      · have he_nn := hp.1 x' y' z' a' b' true
        simp only [Fintype.sum_bool]; linarith
      · have he_nn := hp.1 x' y' z' a' b' false
        simp only [Fintype.sum_bool]; linarith
    let g (x0 y0 : Bool) : ℝ :=
      ∑ u : Bool, ∑ v : Bool, if xor u v = (x0 && y0) then marginalAB p x0 y0 u v else 0
    have hm_lt : g x' y' < 1 := by
      dsimp only [g]
      have hm_tot : (∑ u : Bool, ∑ v : Bool, marginalAB p x' y' u v) = 1 := by
        simp only [marginalAB_apply]
        have h1 := hp.2 x' y' false
        simp only [Fintype.sum_bool] at h1 ⊢; linarith
      have hle : ∀ u v : Bool,
          (if xor u v = (x' && y') then marginalAB p x' y' u v else 0) ≤
            marginalAB p x' y' u v := fun u v ↦ by
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun e0 _ ↦ hp.1 x' y' false u v e0
      have hstrict : (if xor a' b' = (x' && y') then marginalAB p x' y' a' b' else 0) <
          marginalAB p x' y' a' b' := by simp only [hneq, ↓reduceIte]; exact hm_pos
      have hsum_lt : (∑ u : Bool, ∑ v : Bool,
          if xor u v = (x' && y') then marginalAB p x' y' u v else 0) <
          ∑ u : Bool, ∑ v : Bool, marginalAB p x' y' u v := by
        simp_rw [← Fintype.sum_prod_type']
        exact Finset.sum_lt_sum (fun uv _ ↦ hle uv.1 uv.2)
          ⟨(a', b'), Finset.mem_univ _, hstrict⟩
      linarith
    have hm_le : ∀ x0 y0 : Bool, g x0 y0 ≤ 1 := fun x0 y0 ↦ by
      dsimp only [g]
      calc (∑ u : Bool, ∑ v : Bool,
            if xor u v = (x0 && y0) then marginalAB p x0 y0 u v else 0)
          ≤ ∑ u : Bool, ∑ v : Bool, marginalAB p x0 y0 u v :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
              split_ifs
              · exact le_rfl
              · exact Finset.sum_nonneg fun e0 _ ↦ hp.1 x0 y0 false u v e0
        _ = 1 := by
            simp only [marginalAB_apply]
            have h1 := hp.2 x0 y0 false
            simp only [Fintype.sum_bool] at h1 ⊢; linarith
    have hlt_all : (∑ x0 : Bool, ∑ y0 : Bool, g x0 y0) < 4 := by
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      have h00 := hm_le false false
      have h01 := hm_le false true
      have h10 := hm_le true false
      have h11 := hm_le true true
      cases x' <;> cases y' <;> linarith
    have hchsh_lt : chshAB p < 1 := by
      rw [chshAB_def, chshValue_def]
      change (∑ x0 : Bool, ∑ y0 : Bool, g x0 y0) / 4 < 1
      linarith
    rw [nsBound_def] at hmax; linarith
  by_cases hwin : xor a b = (x && y)
  · let f (x0 y0 a0 : Bool) : ℝ := p x0 y0 z a0 (xor a0 (x0 && y0)) e
    have hsum_b : ∀ x0 y0 a0 : Bool, (∑ b0 : Bool, p x0 y0 z a0 b0 e) = f x0 y0 a0 := by
      intro x0 y0 a0
      cases x0 <;> cases y0 <;> cases a0 <;> simp [f]
      · linarith [hzero false false z false true e (by decide)]
      · linarith [hzero false false z true false e (by decide)]
      · linarith [hzero false true z false true e (by decide)]
      · linarith [hzero false true z true false e (by decide)]
      · linarith [hzero true false z false true e (by decide)]
      · linarith [hzero true false z true false e (by decide)]
      · linarith [hzero true true z false false e (by decide)]
      · linarith [hzero true true z true true e (by decide)]
    have hsum_a : ∀ x0 y0 b0 : Bool,
        (∑ a0 : Bool, p x0 y0 z a0 b0 e) = f x0 y0 (xor b0 (x0 && y0)) := by
      intro x0 y0 b0
      cases x0 <;> cases y0 <;> cases b0 <;> simp [f]
      · linarith [hzero false false z true false e (by decide)]
      · linarith [hzero false false z false true e (by decide)]
      · linarith [hzero false true z true false e (by decide)]
      · linarith [hzero false true z false true e (by decide)]
      · linarith [hzero true false z true false e (by decide)]
      · linarith [hzero true false z false true e (by decide)]
      · linarith [hzero true true z false false e (by decide)]
      · linarith [hzero true true z true true e (by decide)]
    have hy_eq : ∀ x0 a0 : Bool, f x0 false a0 = f x0 true a0 := fun x0 a0 ↦ by
      rw [← hsum_b x0 false a0, ← hsum_b x0 true a0]; exact hns.2.1 x0 false true z a0 e
    have hx0 : ∀ b0 : Bool, f false false b0 = f true false b0 := fun b0 ↦ by
      have h := hns.2.2 false true false z b0 e
      rw [hsum_a false false b0, hsum_a true false b0] at h
      simpa using h
    have hx1 : ∀ b0 : Bool, f false true b0 = f true true (!b0) := fun b0 ↦ by
      have h := hns.2.2 false true true z b0 e
      rw [hsum_a false true b0, hsum_a true true b0] at h
      cases b0 <;> simpa using h
    have hflip : f false false false = f false false true := by
      calc f false false false = f false true false := hy_eq false false
        _ = f true true true := hx1 false
        _ = f true false true := (hy_eq true true).symm
        _ = f false false true := (hx0 true).symm
    have hconst : ∀ x0 y0 a0 : Bool, f x0 y0 a0 = f false false false := by
      intro x0 y0 a0
      cases x0 <;> cases y0 <;> cases a0
      · rfl
      · exact hflip.symm
      · exact (hy_eq false false).symm
      · exact (hy_eq false true).symm.trans hflip.symm
      · exact (hx0 false).symm
      · exact (hx0 true).symm.trans hflip.symm
      · exact (hy_eq true false).symm.trans (hx0 false).symm
      · exact (hy_eq true true).symm.trans ((hx0 true).symm.trans hflip.symm)
    have hmarg : marginalE p z e = 2 * f false false false := by
      rw [marginalE_apply]
      simp_rw [hsum_b false false]
      rw [Fintype.sum_bool, hflip]; ring
    have hb_eq : b = xor a (x && y) := by
      cases a <;> cases b <;> cases x <;> cases y <;> simp at hwin ⊢
    rw [prBox2_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hwin h), hb_eq,
      show p x y z a (xor a (x && y)) e = f x y a from rfl, hconst x y a, hmarg]
    ring
  · rw [hzero x y z a b e hwin, prBox2_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hwin),
      zero_mul]

/-- At maximal $\mathcal{AB}$ violation $\beta(\mathcal{A}, \mathcal{B}) = 1$, no-signaling forces
$\beta(\mathcal{B}, \mathcal{E}) = 1/2$. -/
theorem chshBE_eq_half_of_chshAB_eq_nsBound {p : TripartiteCorrelation}
    (hp : IsTripartiteCorr p) (hns : IsNoSignaling3 p) (hmax : chshAB p = nsBound) :
    chshBE p = 1 / 2 := by
  have hle := chshBE_le_nsMonogamyBound hp hns
  rw [hmax, nsBound_def, nsMonogamyBound_def] at hle
  have hge : 1 / 2 ≤ chshBE p := by
    rw [chshBE_def, chshValue_def]
    have hterm : ∀ y z b e : Bool, marginalBE p y z b e = (1 / 2 : ℝ) * marginalE p z e := by
      intro y z b e
      rw [marginalBE_apply]
      simp_rw [prBox_factorization_of_chshAB_eq_nsBound hp hns hmax false y z _ b e,
        ← Finset.sum_mul]
      congr 1
      cases b <;> simp [prBox2_apply]
    simp_rw [hterm]
    have hsum_z : ∀ y z : Bool,
        (∑ b : Bool, ∑ e : Bool,
          if xor b e = (y && z) then (1 / 2 : ℝ) * marginalE p z e else 0) = 1 / 2 := by
      intro y z
      rw [Finset.sum_comm]
      have hb : ∀ e : Bool, (∑ b : Bool,
          if xor b e = (y && z) then (1 / 2 : ℝ) * marginalE p z e else 0) =
          (1 / 2 : ℝ) * marginalE p z e := fun e ↦ by
        cases e <;> cases z <;> cases y <;> simp
      simp_rw [hb, ← Finset.mul_sum, marginalE_sum_eq_one hp z, mul_one]
    simp_rw [hsum_z]
    simp only [Fintype.sum_bool]; norm_num
  linarith

/-! ### Deterministic wirings across all tripartite bipartitions and monogamy curves -/

/-- A deterministic wiring across a $1 \mid 2$ tripartite bipartition, transforming a tripartite
correlation $p(a, b, e \mid x, y, z)$ into an effective bipartite correlation
$\tilde{p}(a', b' \mid x', y')$ (`\label{eq:wiring}`, `\label{fig:wiring}`). -/
@[ext] structure Wiring where
  /-- Single party's local input relabeling $x = F_1(x')$. -/
  f1 : Bool → Bool
  /-- Single party's local output post-processing $a' = F_2(a)$. -/
  f2 : Bool → Bool
  /-- Second grouped party's input choice $y = F_3(y', z, e)$ using communication from the first
  grouped party. -/
  f3 : Bool → Bool → Bool → Bool
  /-- First grouped party's local input choice $z = F_4(y')$. -/
  f4 : Bool → Bool
  /-- Joint output post-processing $b' = F_5(b, e)$ on the grouped pair. -/
  f5 : Bool → Bool → Bool

/-- Effective bipartite correlation $\tilde{p}(a', b' \mid x', y')$ produced by applying `w` across
$\mathcal{A} \mid (\mathcal{B}, \mathcal{E})$ to tripartite correlation `p`. -/
noncomputable def wiredCorrelation (w : Wiring) (p : TripartiteCorrelation) : BinaryBipartiteCorr :=
  fun x' y' a' b' ↦
    ∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
      if w.f2 a = a' ∧ w.f5 b e = b' then
        p (w.f1 x') (w.f3 y' (w.f4 y') e) (w.f4 y') a b e
      else 0

/-- Definitional unfolding of `wiredCorrelation`. -/
lemma wiredCorrelation_def (w : Wiring) (p : TripartiteCorrelation) :
    wiredCorrelation w p = fun x' y' a' b' ↦
      ∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
        if w.f2 a = a' ∧ w.f5 b e = b' then
          p (w.f1 x') (w.f3 y' (w.f4 y') e) (w.f4 y') a b e
        else 0 := rfl

/-- Pointwise evaluation of `wiredCorrelation`. -/
@[simp] lemma wiredCorrelation_apply (w : Wiring) (p : TripartiteCorrelation)
    (x' y' a' b' : Bool) :
    wiredCorrelation w p x' y' a' b' =
      ∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
        if w.f2 a = a' ∧ w.f5 b e = b' then
          p (w.f1 x') (w.f3 y' (w.f4 y') e) (w.f4 y') a b e
        else 0 := rfl

/-- Choice of $1 \mid 2$ tripartite bipartition together with the internal signaling order within
the two-party group (note $\mathcal{A} \mid (\mathcal{E}, \mathcal{B})$ is covered symmetrically;
we include all six ordered $1 \mid 2$ party placements). -/
inductive TripartiteBipartition
  | A_BE
  | A_EB
  | E_BA
  | E_AB
  | B_AE
  | B_EA
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `TripartiteBipartition`. -/
instance instFintypeTripartiteBipartition : Fintype TripartiteBipartition where
  elems := {.A_BE, .A_EB, .E_BA, .E_AB, .B_AE, .B_EA}
  complete bp := by cases bp <;> simp

/-- Party permutation placing the chosen single party in the $\mathcal{A}$ slot and the ordered
two-party group in the $(\mathcal{B}, \mathcal{E})$ slots. -/
def permuteTripartite (bp : TripartiteBipartition) (p : TripartiteCorrelation) :
    TripartiteCorrelation :=
  match bp with
  | .A_BE => p
  | .A_EB => fun x e_in b_in a e_out b_out ↦ p x b_in e_in a b_out e_out
  | .E_BA => fun z y x e b a ↦ p x y z a b e
  | .E_AB => fun z x y e a b ↦ p x y z a b e
  | .B_AE => fun y x z b a e ↦ p x y z a b e
  | .B_EA => fun y z x b e a ↦ p x y z a b e

/-- Definitional unfolding of `permuteTripartite`. -/
lemma permuteTripartite_def (bp : TripartiteBipartition) (p : TripartiteCorrelation) :
    permuteTripartite bp p =
      match bp with
      | .A_BE => p
      | .A_EB => fun x e_in b_in a e_out b_out ↦ p x b_in e_in a b_out e_out
      | .E_BA => fun z y x e b a ↦ p x y z a b e
      | .E_AB => fun z x y e a b ↦ p x y z a b e
      | .B_AE => fun y x z b a e ↦ p x y z a b e
      | .B_EA => fun y z x b e a ↦ p x y z a b e := rfl

/-- Effective bipartite correlation produced by wiring `w` across bipartition `bp`. -/
noncomputable def wiredCorrelationBipartition (bp : TripartiteBipartition) (w : Wiring)
    (p : TripartiteCorrelation) : BinaryBipartiteCorr :=
  wiredCorrelation w (permuteTripartite bp p)

/-- Definitional unfolding of `wiredCorrelationBipartition`. -/
lemma wiredCorrelationBipartition_def (bp : TripartiteBipartition) (w : Wiring)
    (p : TripartiteCorrelation) :
    wiredCorrelationBipartition bp w p = wiredCorrelation w (permuteTripartite bp p) := rfl

/-- Party-swap on a bipartite correlation, exchanging sender and receiver roles in a bipartite RAC.
-/
def swapBipartiteParties (q : BinaryBipartiteCorr) : BinaryBipartiteCorr :=
  fun x y a b ↦ q y x b a

/-- Definitional unfolding of `swapBipartiteParties`. -/
lemma swapBipartiteParties_def (q : BinaryBipartiteCorr) :
    swapBipartiteParties q = fun x y a b ↦ q y x b a := rfl

/-- Pointwise evaluation of `swapBipartiteParties`. -/
@[simp] lemma swapBipartiteParties_apply (q : BinaryBipartiteCorr) (x y a b : Bool) :
    swapBipartiteParties q x y a b = q y x b a := rfl

/-- Bipartite $\mathcal{IC}$ monogamy curve across all wirings (`main.tex:224` and solid blue curve
in `\label{fig:slice}`): $f_{\mathrm{bip\text{-}\mathcal{IC}}}^M(\beta) = \min(\beta_Q, 3/2 -
\beta)$. -/
noncomputable def bipartiteICMonogamyBound (b : ℝ) : ℝ :=
  min tsirelsonBound (nsMonogamyBound b)

/-- Definitional unfolding of `bipartiteICMonogamyBound`. -/
lemma bipartiteICMonogamyBound_def (b : ℝ) :
    bipartiteICMonogamyBound b = min tsirelsonBound (nsMonogamyBound b) := rfl

/-- Quantum CHSH monogamy upper bound
$f_Q^M(\beta) = \frac{1}{2} + \sqrt{\frac{1}{8} - (\beta - \frac{1}{2})^2}$. -/
noncomputable def quantumMonogamyBound (b : ℝ) : ℝ :=
  1 / 2 + Real.sqrt (1 / 8 - (b - 1 / 2) ^ 2)

/-- Definitional unfolding of `quantumMonogamyBound`. -/
lemma quantumMonogamyBound_def (b : ℝ) :
    quantumMonogamyBound b = 1 / 2 + Real.sqrt (1 / 8 - (b - 1 / 2) ^ 2) := rfl

/-- Per-sender multipartite $\mathcal{IC}$ monogamy curve on the two-parameter slice (solid orange
curve in `\label{fig:slice}`):
$$f_{\mathcal{IC}}^M(\beta) = \frac{1}{2}\Bigl(1 + \min\bigl(1 - (2\beta - 1),\,
  \sqrt{1 - 2(2\beta - 1)^2},\, \sqrt{(1 - (2\beta - 1)^2)/2}\bigr)\Bigr).$$ -/
noncomputable def icSliceBound (b : ℝ) : ℝ :=
  (1 + min (1 - (2 * b - 1))
    (min (Real.sqrt (1 - 2 * (2 * b - 1) ^ 2)) (Real.sqrt ((1 - (2 * b - 1) ^ 2) / 2)))) / 2

/-- Definitional unfolding of `icSliceBound`. -/
lemma icSliceBound_def (b : ℝ) :
    icSliceBound b =
      (1 + min (1 - (2 * b - 1))
        (min (Real.sqrt (1 - 2 * (2 * b - 1) ^ 2))
          (Real.sqrt ((1 - (2 * b - 1) ^ 2) / 2)))) / 2 := rfl

/-- Sufficient condition for DIQKD security against individual attacks under a monogamy bound `f`:
$h_2(\beta(\mathcal{A}, \mathcal{B})) < 3 - 4 f(\beta(\mathcal{A}, \mathcal{B}))$. -/
def diqkdSecurityCond (f : ℝ → ℝ) (b : ℝ) : Prop :=
  bitEntropy b < 3 - 4 * f b

/-- Definitional unfolding of `diqkdSecurityCond`. -/
lemma diqkdSecurityCond_def (f : ℝ → ℝ) (b : ℝ) :
    diqkdSecurityCond f b = (bitEntropy b < 3 - 4 * f b) := rfl

/-- Characterization of `diqkdSecurityCond`. -/
@[simp] theorem diqkdSecurityCond_iff (f : ℝ → ℝ) (b : ℝ) :
    diqkdSecurityCond f b ↔ bitEntropy b < 3 - 4 * f b := Iff.rfl

end Papers.arxiv_2405_20115

end

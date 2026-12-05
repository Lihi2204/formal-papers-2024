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

public import Papers.arxiv_2405_20115.Defs
public import Papers.arxiv_2405_20115.MultipartiteIC
public import Papers.arxiv_2405_20115.Protocols

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bipartite Information Causality, Tsirelson's Bound, and Universal Quadratic Criterion

Formalizes the bipartite $(2 \mapsto 1)$ van Dam random access code (RAC) protocol over a
binary symmetric channel (`bipartiteRACPMF`), exact input entropy balance
$H_2(X_1) + H_2(X_2) - H_2(X_1, X_2) = 0$, the bipartite $\mathcal{IC}$ predicate
`BipartiteProtocolIC` bundling Eq. (6) (`\label{eq:firstICnoisy}`) and repaired Eq. (7)
(`\label{eq:recentIC}`), exact mutual information evaluations on the isotropic slice and the
PR-box violation `prBox2_violates_firstIC_noiseless`, the exact Tsirelson bound threshold
(`tsirelson_iff_bipartiteIC_upper`, `tsirelson_iff_bipartiteIC_lower`,
`bipartiteProtocolIC_isotropicBox2_iff`), a universal convex quadratic sufficiency criterion
(`bipQuadFunctional q ≤ 1 → BipartiteProtocolIC q hq`) derived from closed-form protocol mutual
information formulas in both rounds, and instantiation on every classical local bipartite
correlation (`IsLocalBipartiteCorr`). All results use standard Lean axioms.

## Main declarations

- `ProtocolSample2`, `bX1`, `bX2`, `bA`, `bB`, `bM'`, `bGuess`, `bipartiteRACPMF`,
  `bipartiteRACPMF_input_entropy_balance`.
- `BipartiteProtocolIC`, `repaired_eq7_implies_eq6`, `bipartiteProtocolIC_isotropicBox2_iff`.
- `mutualInfoBits_bX1_bGuess_isotropicBox2`, `mutualInfoBits_bX1_bGuess_bM'_isotropicBox2`,
  `mutualInfoBits_bX2_bGuess_isotropicBox2`, `mutualInfoBits_bX2_bGuess_bM'_isotropicBox2`,
  `condMutualInfoBits_bX1_bX2_bGuess_bM'_isotropicBox2`, `prBox2_violates_firstIC_noiseless`.
- `tsirelson_iff_bipartiteIC_upper`, `tsirelson_iff_bipartiteIC_lower`.
- `quadTerm`, `bipPB`, `bipD`, `bipS`, `bipM`, `bipQuadFunctional`,
  `bipartiteProtocolIC_of_bipQuadFunctional_le_one`, `bipQuadFunctional_convex`,
  `bipQuadFunctional_finset_convex`, `bipQuadFunctional_le_one_of_isLocalBipartiteCorr`,
  `bipartiteProtocolIC_of_isLocalBipartiteCorr`.

## Source correspondence

From `main.tex` (`arXiv:2405.20115v1`):
- `\label{eq:firstICnoisy}`, `\label{eq:recentIC}`: `bipartiteRACPMF`, `BipartiteProtocolIC`,
  `repaired_eq7_implies_eq6`, `prBox2_violates_firstIC_noiseless`,
  `tsirelson_iff_bipartiteIC_upper`, `tsirelson_iff_bipartiteIC_lower`,
  `bipartiteProtocolIC_isotropicBox2_iff`, `bipartiteProtocolIC_of_bipQuadFunctional_le_one`,
  `bipartiteProtocolIC_of_isLocalBipartiteCorr`.
-/

public section

namespace Papers.arxiv_2405_20115

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

/-! ### Bipartite (2 -> 1) van Dam RAC protocol (`bipartiteRACPMF`) -/

section BipartiteRAC

/-- Sample space `((x₁, x₂), (a, b), m')` for the bipartite $(2 \mapsto 1)$ van Dam RAC
protocol over a bipartite binary correlation box and a binary symmetric channel. -/
abbrev ProtocolSample2 : Type := (Bool × Bool) × (Bool × Bool) × Bool

/-- Alice's first input bit $X_1$. -/
@[expose] def bX1 (s : ProtocolSample2) : Bool := s.1.1
lemma bX1_def : bX1 = fun s : ProtocolSample2 ↦ s.1.1 := rfl
@[simp] lemma bX1_apply (s : ProtocolSample2) : bX1 s = s.1.1 := rfl

/-- Alice's second input bit $X_2$. -/
@[expose] def bX2 (s : ProtocolSample2) : Bool := s.1.2
lemma bX2_def : bX2 = fun s : ProtocolSample2 ↦ s.1.2 := rfl
@[simp] lemma bX2_apply (s : ProtocolSample2) : bX2 s = s.1.2 := rfl

/-- Alice's correlation box output $a$. -/
@[expose] def bA (s : ProtocolSample2) : Bool := s.2.1.1
lemma bA_def : bA = fun s : ProtocolSample2 ↦ s.2.1.1 := rfl
@[simp] lemma bA_apply (s : ProtocolSample2) : bA s = s.2.1.1 := rfl

/-- Bob's correlation box output $b$. -/
@[expose] def bB (s : ProtocolSample2) : Bool := s.2.1.2
lemma bB_def : bB = fun s : ProtocolSample2 ↦ s.2.1.2 := rfl
@[simp] lemma bB_apply (s : ProtocolSample2) : bB s = s.2.1.2 := rfl

/-- Received noisy channel bit $M'$. -/
@[expose] def bM' (s : ProtocolSample2) : Bool := s.2.2
lemma bM'_def : bM' = fun s : ProtocolSample2 ↦ s.2.2 := rfl
@[simp] lemma bM'_apply (s : ProtocolSample2) : bM' s = s.2.2 := rfl

/-- Bob's decoded guess $G = M' \oplus b$. -/
@[expose] def bGuess (s : ProtocolSample2) : Bool := xor (bM' s) (bB s)
lemma bGuess_def : bGuess = fun s : ProtocolSample2 ↦ xor (bM' s) (bB s) := rfl
@[simp] lemma bGuess_apply (s : ProtocolSample2) : bGuess s = xor (bM' s) (bB s) := rfl

lemma boxOutcome2_sum_eq_one (p : BinaryBipartiteCorr) (hp : IsBipartiteCorr p)
    (x y : Bool) : ∑ ab : Bool × Bool, ENNReal.ofReal (p x y ab.1 ab.2) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ab _ ↦ hp.1 _ _ _ _), Fintype.sum_prod_type, hp.2 x y,
    ENNReal.ofReal_one]

/-- Joint probability mass function of the bipartite $(2 \mapsto 1)$ van Dam RAC protocol
with uniform input bits $(X_1, X_2)$, Alice's box input $x = X_1 \oplus X_2$, Bob's box input $y$,
Alice's message $M = a \oplus X_1$ sent over $\mathrm{BSC}(\varepsilon)$, and Bob's guess
$G = M' \oplus b$. -/
@[expose] noncomputable def bipartiteRACPMF (p : BinaryBipartiteCorr) (hp : IsBipartiteCorr p)
    (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF ProtocolSample2 :=
  (PMF.uniformFintype (Bool × Bool)).bind fun x ↦
    (PMF.ofFintype (fun ab : Bool × Bool ↦ ENNReal.ofReal (p (xor x.1 x.2) y ab.1 ab.2))
      (boxOutcome2_sum_eq_one p hp (xor x.1 x.2) y)).bind fun ab ↦
      (binarySymmetricChannel ε hε0 hε1 (xor ab.1 x.1)).map fun m' ↦ (x, ab, m')

/-- Definitional unfolding of `bipartiteRACPMF`. -/
lemma bipartiteRACPMF_def (p : BinaryBipartiteCorr) (hp : IsBipartiteCorr p) (y : Bool)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    bipartiteRACPMF p hp y ε hε0 hε1 =
      (PMF.uniformFintype (Bool × Bool)).bind fun x ↦
        (PMF.ofFintype (fun ab : Bool × Bool ↦ ENNReal.ofReal (p (xor x.1 x.2) y ab.1 ab.2))
          (boxOutcome2_sum_eq_one p hp (xor x.1 x.2) y)).bind fun ab ↦
          (binarySymmetricChannel ε hε0 hε1 (xor ab.1 x.1)).map fun m' ↦ (x, ab, m') := rfl

/-- Pointwise evaluation of `bipartiteRACPMF`. -/
@[simp] theorem bipartiteRACPMF_apply (p : BinaryBipartiteCorr) (hp : IsBipartiteCorr p)
    (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : ProtocolSample2) :
    bipartiteRACPMF p hp y ε hε0 hε1 s =
      (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (p (xor s.1.1 s.1.2) y s.2.1.1 s.2.1.2) *
        binarySymmetricChannel ε hε0 hε1 (xor s.2.1.1 s.1.1) s.2.2 := by
  classical
  rcases s with ⟨⟨x₁, x₂⟩, ⟨a, b⟩, m'⟩
  rw [bipartiteRACPMF_def, PMF.bind_apply, tsum_eq_single (x₁, x₂) (fun x hx ↦ by
    rw [PMF.bind_apply, tsum_fintype, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun ab _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype, mul_eq_zero]; right
    exact Finset.sum_eq_zero fun m'' _ ↦ by simp [show ((x₁, x₂), (a, b), m') ≠ (x, ab, m'')
      from fun h ↦ hx (congrArg Prod.fst h).symm])]
  rw [PMF.uniformFintype_apply, show (Fintype.card (Bool × Bool) : ℝ≥0∞) = 4 by norm_num,
    PMF.bind_apply, tsum_eq_single (a, b) (fun ab hab ↦ by
      rw [PMF.map_apply, tsum_fintype, mul_eq_zero]; right
      exact Finset.sum_eq_zero fun m'' _ ↦ by
        simp [show ((x₁, x₂), (a, b), m') ≠ ((x₁, x₂), ab, m'') from
          fun h ↦ hab (congrArg (fun z : ProtocolSample2 ↦ z.2.1) h).symm])]
  rw [PMF.ofFintype_apply, PMF.map_apply, tsum_eq_single m' (fun m'' hm ↦ by simp [hm.symm])]
  simp [mul_assoc]

/-- Congruence of `bipartiteRACPMF` under equal bipartite correlation tables. -/
lemma bipartiteRACPMF_congr {p₁ p₂ : BinaryBipartiteCorr} (hp₁ : IsBipartiteCorr p₁)
    (hp₂ : IsBipartiteCorr p₂) (h : p₁ = p₂) (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    bipartiteRACPMF p₁ hp₁ y ε hε0 hε1 = bipartiteRACPMF p₂ hp₂ y ε hε0 hε1 := by subst h; rfl

private lemma log_two_pos_bip : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma ennreal_eq_of_toReal_eq_bip {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : a.toReal = b.toReal) : a = b := (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

private lemma toReal_pmf_map_apply_bip {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (p : PMF Ω) (f : Ω → β) (y : β) :
    (p.map f y).toReal = ∑ s : Ω, if f s = y then (p s).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun s _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> simp_all [eq_comm]

private lemma uniformFintype_map_eq_bip {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [DecidableEq β] (f : α → β)
    (hcard : ∀ b : β, (Finset.univ.filter fun a : α ↦ b = f a).card * Fintype.card β =
      Fintype.card α) : (PMF.uniformFintype α).map f = PMF.uniformFintype β := by
  ext b
  refine ennreal_eq_of_toReal_eq_bip (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
  rw [toReal_pmf_map_apply_bip, PMF.uniformFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, eq_comm (b := b)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have ha0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb0 : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : ((Finset.univ.filter fun a : α ↦ b = f a).card : ℝ) * (Fintype.card β : ℝ) =
      (Fintype.card α : ℝ) := by exact_mod_cast hcard b
  field_simp [ha0, hb0]; linarith

private lemma pmf_map_const_eq_pure_bip {α β : Type*} (q : PMF α) (b : β) :
    q.map (fun _ ↦ b) = PMF.pure b := by
  ext z; rw [PMF.map_apply, PMF.pure_apply]
  by_cases hz : z = b <;> [subst hz; skip] <;> simp [q.tsum_coe, *]

private lemma pmf_bind_const_eq_bip {α β : Type*} (q : PMF α) (r : PMF β) :
    q.bind (fun _ ↦ r) = r := by
  ext z; rw [PMF.bind_apply, ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

/-- The marginal distribution of `(X₁, X₂)` under `bipartiteRACPMF` is uniform on `Bool × Bool`.
-/
theorem bipartiteRACPMF_map_inputs (p : BinaryBipartiteCorr) (hp : IsBipartiteCorr p)
    (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bipartiteRACPMF p hp y ε hε0 hε1).map (fun s ↦ (bX1 s, bX2 s)) =
      PMF.uniformFintype (Bool × Bool) := by
  rw [bipartiteRACPMF_def, PMF.map_bind]
  have hinner : ∀ x : Bool × Bool,
      ((PMF.ofFintype (fun ab : Bool × Bool ↦ ENNReal.ofReal (p (xor x.1 x.2) y ab.1 ab.2))
        (boxOutcome2_sum_eq_one p hp (xor x.1 x.2) y)).bind fun ab ↦
        (binarySymmetricChannel ε hε0 hε1 (xor ab.1 x.1)).map fun m' ↦ (x, ab, m')).map
        (fun s : ProtocolSample2 ↦ (bX1 s, bX2 s)) = PMF.pure x := fun x ↦ by
    rw [PMF.map_bind, show (fun ab : Bool × Bool ↦
        ((binarySymmetricChannel ε hε0 hε1 (xor ab.1 x.1)).map fun m' ↦ (x, ab, m')).map
          (fun s : ProtocolSample2 ↦ (bX1 s, bX2 s))) = fun _ ↦ PMF.pure x from funext fun ab ↦
      by rw [PMF.map_comp]; exact pmf_map_const_eq_pure_bip _ x, pmf_bind_const_eq_bip]
  simp_rw [hinner, PMF.bind_pure]

private lemma shannonEntropyBits_uniform_bit_proj (p : BinaryBipartiteCorr)
    (hp : IsBipartiteCorr p) (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (proj : Bool × Bool → Bool) (f : ProtocolSample2 → Bool)
    (hcomp : f = proj ∘ fun s : ProtocolSample2 ↦ (bX1 s, bX2 s))
    (hcard : ∀ b : Bool, (Finset.univ.filter fun a : Bool × Bool ↦ b = proj a).card *
      Fintype.card Bool = Fintype.card (Bool × Bool)) :
    shannonEntropyBits f (bipartiteRACPMF p hp y ε hε0 hε1).toMeasure = 1 := by
  have hmap : (bipartiteRACPMF p hp y ε hε0 hε1).map f = PMF.uniformFintype Bool := by
    rw [hcomp, ← PMF.map_comp, bipartiteRACPMF_map_inputs]
    exact uniformFintype_map_eq_bip proj hcard
  rw [shannonEntropyBits_def, shannonEntropyRVReal_def,
    PMF.toMeasure_map _ _ Measurable.of_discrete, hmap, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
    Fintype.card_bool, Nat.cast_ofNat, div_self log_two_pos_bip.ne']

/-- Marginal Shannon entropy $H_2(X_1) = 1$ under any `bipartiteRACPMF`. -/
theorem shannonEntropyBits_bX1_bipartiteRACPMF (p : BinaryBipartiteCorr) (hp : IsBipartiteCorr p)
    (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    shannonEntropyBits bX1 (bipartiteRACPMF p hp y ε hε0 hε1).toMeasure = 1 :=
  shannonEntropyBits_uniform_bit_proj p hp y ε hε0 hε1 Prod.fst bX1 rfl
    fun b ↦ by cases b <;> decide

/-- Marginal Shannon entropy $H_2(X_2) = 1$ under any `bipartiteRACPMF`. -/
theorem shannonEntropyBits_bX2_bipartiteRACPMF (p : BinaryBipartiteCorr) (hp : IsBipartiteCorr p)
    (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    shannonEntropyBits bX2 (bipartiteRACPMF p hp y ε hε0 hε1).toMeasure = 1 :=
  shannonEntropyBits_uniform_bit_proj p hp y ε hε0 hε1 Prod.snd bX2 rfl
    fun b ↦ by cases b <;> decide

/-- Joint input Shannon entropy $H_2(X_1, X_2) = 2$ under any `bipartiteRACPMF`. -/
theorem shannonEntropyBits_bX1_bX2_bipartiteRACPMF (p : BinaryBipartiteCorr)
    (hp : IsBipartiteCorr p) (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    shannonEntropyBits (fun s ↦ (bX1 s, bX2 s))
      (bipartiteRACPMF p hp y ε hε0 hε1).toMeasure = 2 := by
  rw [shannonEntropyBits_def, shannonEntropyRVReal_def,
    PMF.toMeasure_map _ _ Measurable.of_discrete, bipartiteRACPMF_map_inputs,
    shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Bool × Bool))).mpr rfl,
    Fintype.card_prod, Fintype.card_bool,
    show (((2 * 2 : ℕ) : ℝ)) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  field_simp [log_two_pos_bip.ne']

/-- Input entropy balance $H_2(X_1) + H_2(X_2) - H_2(X_1, X_2) = 0$ on the right-hand side of
repaired Eq. (7) (`\label{eq:recentIC}`) for every `bipartiteRACPMF`. -/
theorem bipartiteRACPMF_input_entropy_balance (p : BinaryBipartiteCorr) (hp : IsBipartiteCorr p)
    (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let P := (bipartiteRACPMF p hp y ε hε0 hε1).toMeasure
    shannonEntropyBits bX1 P + shannonEntropyBits bX2 P -
      shannonEntropyBits (fun s ↦ (bX1 s, bX2 s)) P = 0 := by
  dsimp only
  rw [shannonEntropyBits_bX1_bipartiteRACPMF, shannonEntropyBits_bX2_bipartiteRACPMF,
    shannonEntropyBits_bX1_bX2_bipartiteRACPMF]; norm_num

/-- Bipartite $(2 \mapsto 1)$ van Dam RAC information causality predicate: across every binary
symmetric channel flip rate $\varepsilon \in [0, 1]$, `q` satisfies both the original bipartite
$\mathcal{IC}$ inequality Eq. (6) (`\label{eq:firstICnoisy}`) and the repaired generalized bipartite
$\mathcal{IC}$ inequality Eq. (7) (`\label{eq:recentIC}`) where
$H_2(X_1) + H_2(X_2) - H_2(X_1, X_2) = 0$. -/
@[expose] def BipartiteProtocolIC (q : BinaryBipartiteCorr) (hq : IsBipartiteCorr q) : Prop :=
  ∀ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
    let P0 := (bipartiteRACPMF q hq false ε h0 h1).toMeasure
    let P1 := (bipartiteRACPMF q hq true ε h0 h1).toMeasure
    let C := infoCapacity (binarySymmetricChannel ε h0 h1)
    mutualInfoBits bX1 bGuess P0 + mutualInfoBits bX2 bGuess P1 ≤ C ∧
      mutualInfoBits bX1 (fun s ↦ (bGuess s, bM' s)) P0 +
        mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s)) P1 +
        condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s)) P1 ≤ C

/-- Definitional unfolding of `BipartiteProtocolIC`. -/
lemma bipartiteProtocolIC_def (q : BinaryBipartiteCorr) (hq : IsBipartiteCorr q) :
    BipartiteProtocolIC q hq =
      ∀ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
        let P0 := (bipartiteRACPMF q hq false ε h0 h1).toMeasure
        let P1 := (bipartiteRACPMF q hq true ε h0 h1).toMeasure
        let C := infoCapacity (binarySymmetricChannel ε h0 h1)
        mutualInfoBits bX1 bGuess P0 + mutualInfoBits bX2 bGuess P1 ≤ C ∧
          mutualInfoBits bX1 (fun s ↦ (bGuess s, bM' s)) P0 +
            mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s)) P1 +
            condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s)) P1 ≤ C := rfl

/-- Characterization of `BipartiteProtocolIC`. -/
@[simp] theorem bipartiteProtocolIC_iff (q : BinaryBipartiteCorr) (hq : IsBipartiteCorr q) :
    BipartiteProtocolIC q hq ↔
      ∀ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
        let P0 := (bipartiteRACPMF q hq false ε h0 h1).toMeasure
        let P1 := (bipartiteRACPMF q hq true ε h0 h1).toMeasure
        let C := infoCapacity (binarySymmetricChannel ε h0 h1)
        mutualInfoBits bX1 bGuess P0 + mutualInfoBits bX2 bGuess P1 ≤ C ∧
          mutualInfoBits bX1 (fun s ↦ (bGuess s, bM' s)) P0 +
            mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s)) P1 +
            condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s)) P1 ≤ C := Iff.rfl

/-- Repaired Eq. (7) (`\label{eq:recentIC}`) automatically implies Eq. (6)
(`\label{eq:firstICnoisy}`) via data processing (`mutualInfoBits_comp_right`) and strong
subadditivity (`condMutualInfoBits_nonneg`). -/
theorem repaired_eq7_implies_eq6 {q : BinaryBipartiteCorr} {hq : IsBipartiteCorr q}
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (h7 :
      let P0 := (bipartiteRACPMF q hq false ε h0 h1).toMeasure
      let P1 := (bipartiteRACPMF q hq true ε h0 h1).toMeasure
      mutualInfoBits bX1 (fun s ↦ (bGuess s, bM' s)) P0 +
        mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s)) P1 +
        condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s)) P1 ≤
        infoCapacity (binarySymmetricChannel ε h0 h1)) :
    mutualInfoBits bX1 bGuess (bipartiteRACPMF q hq false ε h0 h1).toMeasure +
      mutualInfoBits bX2 bGuess (bipartiteRACPMF q hq true ε h0 h1).toMeasure ≤
      infoCapacity (binarySymmetricChannel ε h0 h1) := by
  have hdp0 : mutualInfoBits bX1 bGuess (bipartiteRACPMF q hq false ε h0 h1).toMeasure ≤
      mutualInfoBits bX1 (fun s ↦ (bGuess s, bM' s))
        (bipartiteRACPMF q hq false ε h0 h1).toMeasure :=
    mutualInfoBits_comp_right (U := bX1) (V := fun s ↦ (bGuess s, bM' s)) (g := Prod.fst)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable measurable_fst
  have hdp1 : mutualInfoBits bX2 bGuess (bipartiteRACPMF q hq true ε h0 h1).toMeasure ≤
      mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s))
        (bipartiteRACPMF q hq true ε h0 h1).toMeasure :=
    mutualInfoBits_comp_right (U := bX2) (V := fun s ↦ (bGuess s, bM' s)) (g := Prod.fst)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable measurable_fst
  have hcmi : 0 ≤ condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s))
        (bipartiteRACPMF q hq true ε h0 h1).toMeasure :=
    condMutualInfoBits_nonneg Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  dsimp only at h7; linarith

private lemma eff_noise_bounds {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) : 0 ≤ (1 - (1 - 2 * ε) * α) / 2 ∧ (1 - (1 - 2 * ε) * α) / 2 ≤ 1 :=
  ⟨by nlinarith, by nlinarith⟩

private lemma map_bipartiteRACPMF_isotropic_pair {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y : Bool) :
    let δ := (1 - (1 - 2 * ε) * α) / 2
    have hδ := eff_noise_bounds hα0 hα1 hε0 hε1
    (bipartiteRACPMF (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
        y ε hε0 hε1).map (fun s ↦ (if y then bX2 s else bX1 s, bGuess s)) =
      channelJointPMF (PMF.uniformFintype Bool) (binarySymmetricChannel δ hδ.1 hδ.2) := by
  intro δ hδ; ext ⟨x, g⟩
  refine ennreal_eq_of_toReal_eq_bip (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
  rw [toReal_pmf_map_apply_bip, channelJointPMF_apply, ENNReal.toReal_mul,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ← one_div, toReal_binarySymmetricChannel_apply]
  have hp_nn := (isBipartiteCorr_isotropicBox2 hα0 hα1).1
  have h4 : (4 : ℝ≥0∞)⁻¹.toReal = 1 / 4 := by rw [ENNReal.toReal_inv]; norm_num
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, bX1_apply, bX2_apply, bGuess_apply, bM'_apply,
    bB_apply, Prod.mk.injEq, bipartiteRACPMF_apply, ENNReal.toReal_mul, h4,
    ENNReal.toReal_ofReal (hp_nn _ _ _ _), toReal_binarySymmetricChannel_apply,
    isotropicBox2_apply, prBox2_apply, whiteNoise2_apply]
  cases y <;> cases x <;> cases g <;> simp <;> ring

private lemma mutualInfoBits_bX_bGuess_isotropicBox2 {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y : Bool) :
    let P : Measure ProtocolSample2 :=
      (bipartiteRACPMF (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
        y ε hε0 hε1).toMeasure
    mutualInfoBits (fun s ↦ if y then bX2 s else bX1 s) bGuess P =
      1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2) := by
  intro P; set δ := (1 - (1 - 2 * ε) * α) / 2; have hδ := eff_noise_bounds hα0 hα1 hε0 hε1
  have hmap : P.map (fun s ↦ (if y then bX2 s else bX1 s, bGuess s)) =
      (channelJointPMF (PMF.uniformFintype Bool)
        (binarySymmetricChannel δ hδ.1 hδ.2)).toMeasure := by
    rw [← map_bipartiteRACPMF_isotropic_pair hα0 hα1 hε0 hε1 y,
      PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [mutualInfoBits_def, mutualInfoRV_def, hmap, toReal_mutualInfo_channelJointPMF,
    channelMutualInfo_uniformFintype_binarySymmetricChannel, ← bitEntropy_def, ← bitEntropy_one_sub]
  congr 2; ring

/-- Exact mutual information $I_2(X_1 : G)$ at Bob's input $y = \mathrm{false}$ on
`isotropicBox2 α`. -/
theorem mutualInfoBits_bX1_bGuess_isotropicBox2 {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let P₀ : Measure ProtocolSample2 :=
      (bipartiteRACPMF (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
        false ε hε0 hε1).toMeasure
    mutualInfoBits bX1 bGuess P₀ = 1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2) :=
  mutualInfoBits_bX_bGuess_isotropicBox2 hα0 hα1 hε0 hε1 false

/-- Exact mutual information $I_2(X_2 : G)$ at Bob's input $y = \mathrm{true}$ on
`isotropicBox2 α`. -/
theorem mutualInfoBits_bX2_bGuess_isotropicBox2 {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let P₁ : Measure ProtocolSample2 :=
      (bipartiteRACPMF (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
        true ε hε0 hε1).toMeasure
    mutualInfoBits bX2 bGuess P₁ = 1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2) :=
  mutualInfoBits_bX_bGuess_isotropicBox2 hα0 hα1 hε0 hε1 true

/-- Noiseless PR-box violation of the bipartite $\mathcal{IC}$ criterion: using `prBox2` and a
noiseless $1$-bit channel ($\varepsilon = 0$, $C = 1$), the van Dam protocol achieves
$I_2(X_1 : G_1) + I_2(X_2 : G_2) = 1 + 1 = 2 > 1$. -/
theorem prBox2_violates_firstIC_noiseless :
    let P₀ := (bipartiteRACPMF prBox2 isBipartiteCorr_prBox2 false 0 le_rfl zero_le_one).toMeasure
    let P₁ := (bipartiteRACPMF prBox2 isBipartiteCorr_prBox2 true 0 le_rfl zero_le_one).toMeasure
    mutualInfoBits bX1 bGuess P₀ + mutualInfoBits bX2 bGuess P₁ = 2 ∧
      mutualInfoBits bX1 bGuess P₀ + mutualInfoBits bX2 bGuess P₁ >
        infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) := by
  have hpr : prBox2 = isotropicBox2 1 := by ext x y a b; simp [prBox2_apply, isotropicBox2_apply]
  have hpmf0 := bipartiteRACPMF_congr isBipartiteCorr_prBox2
    (isBipartiteCorr_isotropicBox2 zero_le_one le_rfl) hpr false 0 le_rfl zero_le_one
  have hpmf1 := bipartiteRACPMF_congr isBipartiteCorr_prBox2
    (isBipartiteCorr_isotropicBox2 zero_le_one le_rfl) hpr true 0 le_rfl zero_le_one
  have h0 := mutualInfoBits_bX1_bGuess_isotropicBox2 (α := 1) (ε := 0) zero_le_one le_rfl
    le_rfl zero_le_one
  have h1 := mutualInfoBits_bX2_bGuess_isotropicBox2 (α := 1) (ε := 0) zero_le_one le_rfl
    le_rfl zero_le_one
  dsimp only at h0 h1
  have hb1 : bitEntropy 1 = 0 := by rw [bitEntropy_def, Real.qaryEntropyBase_one]; simp
  have hsum : mutualInfoBits bX1 bGuess
      (bipartiteRACPMF prBox2 isBipartiteCorr_prBox2 false 0 le_rfl zero_le_one).toMeasure +
      mutualInfoBits bX2 bGuess
      (bipartiteRACPMF prBox2 isBipartiteCorr_prBox2 true 0 le_rfl zero_le_one).toMeasure =
      2 := by rw [hpmf0, hpmf1, h0, h1]; norm_num [hb1]
  exact ⟨hsum, by
    rw [hsum, ← phiInfo_eq_infoCapacity_bsc le_rfl zero_le_one,
      show (1 - 2 * (0 : ℝ)) = 1 by norm_num, phiInfo_one]
    norm_num⟩

end BipartiteRAC

/-! ### Universal convex quadratic sufficiency criterion and round mutual informations -/

section UniversalQuadraticCriterion

/-- Quadratic normalized Fisher-information term $u^2 / w$ (returning $0$ when $w = 0$). -/
@[expose] noncomputable def quadTerm (w u : ℝ) : ℝ := if w = 0 then 0 else u ^ 2 / w
lemma quadTerm_def (w u : ℝ) : quadTerm w u = if w = 0 then 0 else u ^ 2 / w := rfl
@[simp] theorem quadTerm_zero_left (u : ℝ) : quadTerm 0 u = 0 := by simp [quadTerm_def]
@[simp] theorem quadTerm_zero_right (w : ℝ) : quadTerm w 0 = 0 := by
  rw [quadTerm_def]; split_ifs <;> simp
@[simp] theorem quadTerm_neg_right (w u : ℝ) : quadTerm w (-u) = quadTerm w u := by
  rw [quadTerm_def, quadTerm_def]; split_ifs <;> simp

/-- Bob's marginal probability $p_B(b \mid y) = q(0, b \mid 0, y) + q(1, b \mid 0, y)$ (matching
$q(0, b \mid 1, y) + q(1, b \mid 1, y)$ under no-signaling). -/
@[expose] noncomputable def bipPB (q : BinaryBipartiteCorr) (y b : Bool) : ℝ :=
  q false y false b + q false y true b
lemma bipPB_def (q : BinaryBipartiteCorr) (y b : Bool) :
    bipPB q y b = q false y false b + q false y true b := rfl
@[simp] lemma bipPB_apply (q : BinaryBipartiteCorr) (y b : Bool) :
    bipPB q y b = q false y false b + q false y true b := rfl

/-- Alice's signed outcome bias $D(x, y, b) = q(0, b \mid x, y) - q(1, b \mid x, y)$. -/
@[expose] noncomputable def bipD (q : BinaryBipartiteCorr) (x y b : Bool) : ℝ :=
  q x y false b - q x y true b
lemma bipD_def (q : BinaryBipartiteCorr) (x y b : Bool) :
    bipD q x y b = q x y false b - q x y true b := rfl
@[simp] lemma bipD_apply (q : BinaryBipartiteCorr) (x y b : Bool) :
    bipD q x y b = q x y false b - q x y true b := rfl

/-- Average bias $S(y, b) = \frac{1}{2}(D(0, y, b) + D(1, y, b))$ for Bob's input $y$ and output
$b$. -/
@[expose] noncomputable def bipS (q : BinaryBipartiteCorr) (y b : Bool) : ℝ :=
  (bipD q false y b + bipD q true y b) / 2
lemma bipS_def (q : BinaryBipartiteCorr) (y b : Bool) :
    bipS q y b = (bipD q false y b + bipD q true y b) / 2 := rfl
@[simp] lemma bipS_apply (q : BinaryBipartiteCorr) (y b : Bool) :
    bipS q y b = (bipD q false y b + bipD q true y b) / 2 := rfl

/-- Difference bias $M(y, b) = \frac{1}{2}(D(0, y, b) - D(1, y, b))$ for Bob's input $y$ and
output $b$. -/
@[expose] noncomputable def bipM (q : BinaryBipartiteCorr) (y b : Bool) : ℝ :=
  (bipD q false y b - bipD q true y b) / 2
lemma bipM_def (q : BinaryBipartiteCorr) (y b : Bool) :
    bipM q y b = (bipD q false y b - bipD q true y b) / 2 := rfl
@[simp] lemma bipM_apply (q : BinaryBipartiteCorr) (y b : Bool) :
    bipM q y b = (bipD q false y b - bipD q true y b) / 2 := rfl

/-- Universal quadratic bipartite $\mathcal{IC}$ functional $Q(q)$ dominating both Eq. (6) and
repaired Eq. (7) normalized by BSC channel capacity for every valid no-signaling bipartite
correlation `q`. -/
@[expose] noncomputable def bipQuadFunctional (q : BinaryBipartiteCorr) : ℝ :=
  (∑ b0 : Bool, quadTerm (bipPB q false b0) (bipS q false b0)) +
    (1 / 2 : ℝ) * ∑ b1 : Bool,
      (quadTerm (bipPB q true b1 + bipS q true b1) (bipM q true b1) +
        quadTerm (bipPB q true b1 - bipS q true b1) (bipM q true b1))

lemma bipQuadFunctional_def (q : BinaryBipartiteCorr) :
    bipQuadFunctional q =
      (∑ b0 : Bool, quadTerm (bipPB q false b0) (bipS q false b0)) +
        (1 / 2 : ℝ) * ∑ b1 : Bool,
          (quadTerm (bipPB q true b1 + bipS q true b1) (bipM q true b1) +
            quadTerm (bipPB q true b1 - bipS q true b1) (bipM q true b1)) := rfl

/-- Under `IsNoSignaling2 q`, `q x y false b + q x y true b = bipPB q y b` for every input `x`. -/
theorem bipPB_eq_of_isNoSignaling2 {q : BinaryBipartiteCorr} (hns : IsNoSignaling2 q)
    (x y b : Bool) : q x y false b + q x y true b = bipPB q y b := by
  have h := hns.2 x false y b; simp only [Fintype.sum_bool] at h; rw [bipPB_apply]; linarith

private lemma bipS_M_abs_le_of_bounds (r : BinaryBipartiteCorr) (hr_nn : ∀ x y a b, 0 ≤ r x y a b)
    (hr_ns : ∀ x y b, r x y false b + r x y true b = bipPB r y b) (y b : Bool) :
    |bipS r y b| + |bipM r y b| ≤ bipPB r y b := by
  have hpb0 := hr_ns false y b; have hpb1 := hr_ns true y b
  have h1 := hr_nn false y false b; have h2 := hr_nn false y true b
  have h3 := hr_nn true y false b; have h4 := hr_nn true y true b
  rw [bipS_apply, bipM_apply, bipD_apply, bipD_apply]
  rcases le_total 0 ((r false y false b - r false y true b +
      (r true y false b - r true y true b)) / 2) with hs | hs <;>
    rcases le_total 0 ((r false y false b - r false y true b -
      (r true y false b - r true y true b)) / 2) with hm | hm <;>
    [rw [abs_of_nonneg hs, abs_of_nonneg hm]; rw [abs_of_nonneg hs, abs_of_nonpos hm];
     rw [abs_of_nonpos hs, abs_of_nonneg hm]; rw [abs_of_nonpos hs, abs_of_nonpos hm]] <;> linarith

/-- Under `IsBipartiteCorr q` and `IsNoSignaling2 q`, $|S(y, b)| + |M(y, b)| \le p_B(b \mid y)$. -/
theorem bipS_M_abs_le_bipPB {q : BinaryBipartiteCorr} (hq : IsBipartiteCorr q)
    (hns : IsNoSignaling2 q) (y b : Bool) : |bipS q y b| + |bipM q y b| ≤ bipPB q y b :=
  bipS_M_abs_le_of_bounds q hq.1 (bipPB_eq_of_isNoSignaling2 hns) y b

private lemma binary_condEntropy_term_bip {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) - (u * Real.log ((u + v) / u) + v * Real.log ((u + v) / v)) / Real.log 2 =
      weightedPhi (u + v) (u - v) := by
  by_cases hw : u + v = 0
  · simp [le_antisymm (by linarith) hu, le_antisymm (by linarith) hv]
  · rw [weightedPhi_of_ne_zero hw, phiInfo_def, bitEntropy_def, Real.qaryEntropyBase_def,
      Nat.cast_ofNat, Real.qaryEntropy_two,
      show (1 + (u - v) / (u + v)) / 2 = u / (u + v) by field_simp [hw]; ring]
    have hlog : ∀ x : ℝ, (u + v) * (-(x / (u + v) * Real.log (x / (u + v)))) =
        x * Real.log ((u + v) / x) := fun x ↦ by
      by_cases hx : x = 0 <;> [simp [hx];
        (rw [show Real.log (x / (u + v)) = -Real.log ((u + v) / x) by rw [← Real.log_inv, inv_div]];
         field_simp [hw])]
    have hbin : (u + v) * Real.binEntropy (u / (u + v)) =
        u * Real.log ((u + v) / u) + v * Real.log ((u + v) / v) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        show 1 - u / (u + v) = v / (u + v) by field_simp [hw]; ring]
      simp only [Real.negMulLog_def]
      rw [show -(u / (u + v)) * Real.log (u / (u + v)) =
          -((u / (u + v)) * Real.log (u / (u + v))) by ring,
        show -(v / (u + v)) * Real.log (v / (u + v)) =
          -((v / (u + v)) * Real.log (v / (u + v))) by ring, mul_add, hlog u, hlog v]
    have hlog2 : Real.log 2 ≠ 0 := log_two_pos_bip.ne'
    field_simp [hlog2]; linarith [hbin]

private lemma condEntropyBits_bit_of_table {Ω Z : Type*} [Finite Ω] [MeasurableSpace Ω]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p : PMF Ω) (B : Ω → Bool) (V : Ω → Z) (hB : Measurable B) (hV : Measurable V)
    (m0 m1 : Z → ℝ) (hm_sum : ∑ z : Z, (m0 z + m1 z) = 1)
    (hp0 : ∀ z, (p.map (fun ω ↦ (B ω, V ω)) (false, z)).toReal = m0 z)
    (hp1 : ∀ z, (p.map (fun ω ↦ (B ω, V ω)) (true, z)).toReal = m1 z) :
    1 - condEntropyBits B V p.toMeasure = ∑ z : Z, weightedPhi (m0 z + m1 z) (m0 z - m1 z) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  set ρ := p.toMeasure.map (fun ω ↦ (B ω, V ω))
  have hm0_nn : ∀ z, 0 ≤ m0 z := fun z ↦ by rw [← hp0 z]; exact ENNReal.toReal_nonneg
  have hm1_nn : ∀ z, 0 ≤ m1 z := fun z ↦ by rw [← hp1 z]; exact ENNReal.toReal_nonneg
  have hsing_f : ∀ z, ρ.real {(false, z)} = m0 z := fun z ↦ by
    rw [Measure.real, show ρ = (p.map fun ω ↦ (B ω, V ω)).toMeasure from
      PMF.toMeasure_map _ p (hB.prodMk hV),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hp0 z]
  have hsing_t : ∀ z, ρ.real {(true, z)} = m1 z := fun z ↦ by
    rw [Measure.real, show ρ = (p.map fun ω ↦ (B ω, V ω)).toMeasure from
      PMF.toMeasure_map _ p (hB.prodMk hV),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hp1 z]
  have hsnd : ∀ z, ρ.snd.real {z} = m0 z + m1 z := fun z ↦ by
    have hm : ρ.snd = (p.map V).toMeasure := by
      rw [show ρ = p.toMeasure.map (fun ω ↦ (B ω, V ω)) from rfl,
        Measure.snd_map_prodMk₀ hB.aemeasurable hV.aemeasurable, PMF.toMeasure_map V p hV]
    rw [hm, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      toReal_pmf_map_apply_bip]
    have hsum_b : (∑ s : Ω, if V s = z then (p s).toReal else 0) =
        ∑ b : Bool, (p.map (fun ω ↦ (B ω, V ω)) (b, z)).toReal := by
      simp_rw [toReal_pmf_map_apply_bip]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; cases B s <;> simp [Prod.ext_iff]
    rw [hsum_b, Fintype.sum_bool, hp0 z, hp1 z, add_comm]
  rw [condEntropyBits_def, condEntropyRVReal_def]
  change 1 - condEntropyReal ρ / Real.log 2 = _; rw [condEntropyReal_def]
  conv_lhs => rw [← hm_sum]
  simp_rw [← hsnd]; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Fintype.sum_bool, add_comm (ρ.real {(true, z)} * _), hsing_f z, hsing_t z, hsnd z]
  exact binary_condEntropy_term_bip (hm0_nn z) (hm1_nn z)

private lemma sum_prot2_collapse {α β : Type*} [Finite α] [Fintype β] [DecidableEq α]
    (e : ProtocolSample2 ≃ α × β) (f : ProtocolSample2 → ℝ) (t : α) :
    (∑ s : ProtocolSample2, if (e s).1 = t then f s else 0) = ∑ u : β, f (e.symm (t, u)) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [← Equiv.sum_comp e.symm]; simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have h1 : ∀ a : α, (∑ u : β, if a = t then f (e.symm (a, u)) else 0) =
      if a = t then ∑ u : β, f (e.symm (a, u)) else 0 := fun a ↦ by split_ifs <;> simp
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma toReal_bipartiteRACPMF_apply (q : BinaryBipartiteCorr) (hq : IsBipartiteCorr q)
    (y : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x₁ x₂ a b m' : Bool) :
    (bipartiteRACPMF q hq y ε hε0 hε1 ((x₁, x₂), (a, b), m')).toReal =
      (1 / 4 : ℝ) * q (xor x₁ x₂) y a b * (if m' = xor a x₁ then 1 - ε else ε) := by
  rw [bipartiteRACPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    show (4 : ℝ≥0∞).toReal = 4 by norm_num, one_div,
    ENNReal.toReal_ofReal (hq.1 _ _ _ _), toReal_binarySymmetricChannel_apply]

/-- Exact closed-form mutual information for Round $0$ ($y = \mathrm{false}$) of `bipartiteRACPMF`
for any valid no-signaling bipartite correlation `q`:
$$I_2(X_1 : G_0, M') = \sum_{b_0 \in \{0, 1\}} \mathrm{weightedPhi}\bigl(p_B(b_0 \mid 0),\,
  (1 - 2\varepsilon)\, S(0, b_0)\bigr).$$ -/
theorem bipartiteRACPMF_round0_mi (q : BinaryBipartiteCorr) (hq : IsBipartiteCorr q)
    (hns : IsNoSignaling2 q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let P0 := (bipartiteRACPMF q hq false ε hε0 hε1).toMeasure
    mutualInfoBits bX1 (fun s ↦ (bGuess s, bM' s)) P0 =
      ∑ b0 : Bool, weightedPhi (bipPB q false b0) ((1 - 2 * ε) * bipS q false b0) := by
  intro P0; set c := 1 - 2 * ε; let p := bipartiteRACPMF q hq false ε hε0 hε1
  let e : Bool × Bool ≃ᵐ Bool × Bool :=
    { toFun := fun v ↦ (xor v.2 v.1, v.2), invFun := fun v ↦ (xor v.2 v.1, v.2),
      left_inv := fun ⟨g, m'⟩ ↦ by cases g <;> cases m' <;> rfl,
      right_inv := fun ⟨b, m'⟩ ↦ by cases b <;> cases m' <;> rfl,
      measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
  have hcomp_v : (fun s : ProtocolSample2 ↦ (bB s, bM' s)) =
      e ∘ (fun s : ProtocolSample2 ↦ (bGuess s, bM' s)) := by
    funext s; simp only [Function.comp_apply, e, bGuess_apply]; cases bM' s <;> cases bB s <;> simp
  have hce : condEntropyBits bX1 (fun s ↦ (bGuess s, bM' s)) P0 =
      condEntropyBits bX1 (fun s ↦ (bB s, bM' s)) P0 := by
    rw [condEntropyBits_def, condEntropyBits_def, hcomp_v,
      condEntropyRVReal_comp_equiv_right e Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable]
  rw [mutualInfoBits_eq_sub_cond Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, shannonEntropyBits_bX1_bipartiteRACPMF, hce]
  let eSum : ProtocolSample2 ≃ (Bool × Bool × Bool) × (Bool × Bool) :=
    { toFun := fun s ↦ ((bX1 s, bB s, bM' s), (bX2 s, bA s)),
      invFun := fun u ↦ ((u.1.1, u.2.1), (u.2.2, u.1.2.1), u.1.2.2),
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hlaw : ∀ (x₁ b₀ m' : Bool), ((p.map fun s ↦ (bX1 s, bB s, bM' s)) (x₁, b₀, m')).toReal =
      (bipPB q false b₀ + boolSign (xor x₁ m') * c * bipS q false b₀) / 4 := fun x₁ b₀ m' ↦ by
    rw [toReal_pmf_map_apply_bip, show (∑ s : ProtocolSample2,
        if (bX1 s, bB s, bM' s) = (x₁, b₀, m') then (p s).toReal else 0) =
        ∑ x₂ : Bool, ∑ a : Bool, (p ((x₁, x₂), (a, b₀), m')).toReal from by
      simpa [eSum, Fintype.sum_prod_type] using
        sum_prot2_collapse eSum (fun s ↦ (p s).toReal) (x₁, b₀, m')]
    dsimp only [p]; simp_rw [toReal_bipartiteRACPMF_apply]
    have hpb := bipPB_eq_of_isNoSignaling2 hns (xor x₁ true) false b₀
    have hpb0 := bipPB_eq_of_isNoSignaling2 hns (xor x₁ false) false b₀
    simp only [Fintype.sum_bool, boolSign_def, bipS_apply, bipD_apply, bipPB_apply, c] at hpb hpb0 ⊢
    cases x₁ <;> cases m' <;> simp at hpb hpb0 ⊢ <;> linarith
  have hm_sum : ∑ z : Bool × Bool,
      ((bipPB q false z.1 + boolSign z.2 * c * bipS q false z.1) / 4 +
       (bipPB q false z.1 + boolSign (xor true z.2) * c * bipS q false z.1) / 4) = 1 := by
    have hnorm := hq.2 false false
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bipPB_apply, Bool.true_xor,
      Bool.not_true, Bool.not_false, boolSign_false, boolSign_true] at hnorm ⊢; linarith
  rw [condEntropyBits_bit_of_table p bX1 (fun s ↦ (bB s, bM' s)) Measurable.of_discrete
      Measurable.of_discrete
      (fun z ↦ (bipPB q false z.1 + boolSign z.2 * c * bipS q false z.1) / 4)
      (fun z ↦ (bipPB q false z.1 + boolSign (xor true z.2) * c * bipS q false z.1) / 4)
      hm_sum (fun ⟨b₀, m'⟩ ↦ by rw [hlaw false b₀ m']; simp)
      (fun ⟨b₀, m'⟩ ↦ by rw [hlaw true b₀ m']), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  simp only [Fintype.sum_bool, Bool.true_xor, Bool.not_true, Bool.not_false, boolSign_false,
    boolSign_true]
  rw [show (bipPB q false b₀ + 1 * c * bipS q false b₀) / 4 +
      (bipPB q false b₀ + -1 * c * bipS q false b₀) / 4 = (1 / 2 : ℝ) * bipPB q false b₀ by ring,
    show (bipPB q false b₀ + 1 * c * bipS q false b₀) / 4 -
      (bipPB q false b₀ + -1 * c * bipS q false b₀) / 4 = (1 / 2 : ℝ) * (c * bipS q false b₀)
      by ring,
    show (bipPB q false b₀ + -1 * c * bipS q false b₀) / 4 +
      (bipPB q false b₀ + 1 * c * bipS q false b₀) / 4 = (1 / 2 : ℝ) * bipPB q false b₀ by ring,
    show (bipPB q false b₀ + -1 * c * bipS q false b₀) / 4 -
      (bipPB q false b₀ + 1 * c * bipS q false b₀) / 4 = -((1 / 2 : ℝ) * (c * bipS q false b₀))
      by ring,
    weightedPhi_neg_right, weightedPhi_mul_pos (by norm_num)]; ring

/-- Exact closed-form information sum for Round $1$ ($y = \mathrm{true}$) of `bipartiteRACPMF`
for any valid no-signaling bipartite correlation `q`:
$$I_2(X_2 : G_1, M') + I_2(X_1 : X_2 \mid G_1, M') = \frac{1}{2}\sum_{b_1 \in \{0, 1\}}
  \Bigl(\mathrm{weightedPhi}\bigl(p_B(b_1 \mid 1) + c S(1, b_1),\, c M(1, b_1)\bigr)
  + \mathrm{weightedPhi}\bigl(p_B(b_1 \mid 1) - c S(1, b_1),\, c M(1, b_1)\bigr)\Bigr).$$ -/
theorem bipartiteRACPMF_round1_mi (q : BinaryBipartiteCorr) (hq : IsBipartiteCorr q)
    (hns : IsNoSignaling2 q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let P1 := (bipartiteRACPMF q hq true ε hε0 hε1).toMeasure
    let c := 1 - 2 * ε
    mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s)) P1 +
        condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s)) P1 =
      (1 / 2 : ℝ) * ∑ b1 : Bool,
        (weightedPhi (bipPB q true b1 + c * bipS q true b1) (c * bipM q true b1) +
          weightedPhi (bipPB q true b1 - c * bipS q true b1) (c * bipM q true b1)) := by
  intro P1 c; let p := bipartiteRACPMF q hq true ε hε0 hε1
  have hchain : mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s)) P1 +
      condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s)) P1 =
      mutualInfoBits bX2 (fun s ↦ (bX1 s, bB s, bM' s)) P1 := by
    rw [condMutualInfoBits_comm Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      condMutualInfoBits_chain Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    let e : Bool × (Bool × Bool) ≃ᵐ Bool × (Bool × Bool) :=
      { toFun := fun v ↦ (v.1, xor v.2.2 v.2.1, v.2.2),
        invFun := fun v ↦ (v.1, xor v.2.2 v.2.1, v.2.2),
        left_inv := fun ⟨_, g, m'⟩ ↦ by cases g <;> cases m' <;> rfl,
        right_inv := fun ⟨_, b, m'⟩ ↦ by cases b <;> cases m' <;> rfl,
        measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
    have hcomp : (fun s : ProtocolSample2 ↦ (bX1 s, bB s, bM' s)) =
        e ∘ (fun s : ProtocolSample2 ↦ (bX1 s, bGuess s, bM' s)) := by
      funext s; simp only [Function.comp_apply, e, bGuess_apply]
      cases bM' s <;> cases bB s <;> simp
    have hcomp' : (fun s : ProtocolSample2 ↦ (bX1 s, bGuess s, bM' s)) =
        e.symm ∘ (fun s : ProtocolSample2 ↦ (bX1 s, bB s, bM' s)) := by
      funext s; simp only [Function.comp_apply, e, bGuess_apply]
      cases bM' s <;> cases bB s <;> simp
    have hdp := mutualInfoBits_comp_right (U := bX2) (V := fun s ↦ (bX1 s, bGuess s, bM' s))
      (g := e) (P := P1) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable e.measurable
    have hdp' := mutualInfoBits_comp_right (U := bX2) (V := fun s ↦ (bX1 s, bB s, bM' s))
      (g := e.symm) (P := P1) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable e.symm.measurable
    rw [← hcomp] at hdp; rw [← hcomp'] at hdp'; linarith
  rw [hchain, mutualInfoBits_eq_sub_cond Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, shannonEntropyBits_bX2_bipartiteRACPMF]
  let eSum : ProtocolSample2 ≃ (Bool × Bool × Bool × Bool) × Bool :=
    { toFun := fun s ↦ ((bX2 s, bX1 s, bB s, bM' s), bA s),
      invFun := fun u ↦ ((u.1.2.1, u.1.1), (u.2, u.1.2.2.1), u.1.2.2.2),
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl }
  have hlaw : ∀ (x₂ x₁ b₁ m' : Bool),
      ((p.map fun s ↦ (bX2 s, bX1 s, bB s, bM' s)) (x₂, x₁, b₁, m')).toReal =
        (bipPB q true b₁ + boolSign (xor x₁ m') * c *
          (if xor x₁ x₂ then bipD q true true b₁ else bipD q false true b₁)) / 8 := by
    intro x₂ x₁ b₁ m'; rw [toReal_pmf_map_apply_bip]
    rw [show (∑ s : ProtocolSample2, if (bX2 s, bX1 s, bB s, bM' s) = (x₂, x₁, b₁, m') then
        (p s).toReal else 0) = ∑ a : Bool, (p ((x₁, x₂), (a, b₁), m')).toReal from by
      simpa [eSum] using sum_prot2_collapse eSum (fun s ↦ (p s).toReal) (x₂, x₁, b₁, m')]
    dsimp only [p]; simp_rw [toReal_bipartiteRACPMF_apply]
    have hpb1 := bipPB_eq_of_isNoSignaling2 hns true true b₁
    simp only [Fintype.sum_bool, boolSign_def, bipD_apply, bipPB_apply, c] at hpb1 ⊢
    cases x₁ <;> cases x₂ <;> cases m' <;> simp at hpb1 ⊢ <;> linarith
  let m0 (z : Bool × Bool × Bool) : ℝ :=
    (bipPB q true z.2.1 + boolSign (xor z.1 z.2.2) * c * bipD q z.1 true z.2.1) / 8
  let m1 (z : Bool × Bool × Bool) : ℝ :=
    (bipPB q true z.2.1 + boolSign (xor z.1 z.2.2) * c * bipD q (!z.1) true z.2.1) / 8
  have hm_sum : ∑ z : Bool × Bool × Bool, (m0 z + m1 z) = 1 := by
    have hnorm := hq.2 false true
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, m0, m1, bipPB_apply, bipD_apply,
      Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, boolSign_false,
      boolSign_true] at hnorm ⊢; linarith
  rw [condEntropyBits_bit_of_table p bX2 (fun s ↦ (bX1 s, bB s, bM' s))
      Measurable.of_discrete Measurable.of_discrete m0 m1 hm_sum
      (fun ⟨x₁, b₁, m'⟩ ↦ by rw [hlaw false x₁ b₁ m']; cases x₁ <;> simp [m0])
      (fun ⟨x₁, b₁, m'⟩ ↦ by rw [hlaw true x₁ b₁ m']; cases x₁ <;> simp [m1]),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hrow : ∀ x₁ : Bool,
      (∑ b₁ : Bool, ∑ m' : Bool,
        weightedPhi (m0 (x₁, b₁, m') + m1 (x₁, b₁, m')) (m0 (x₁, b₁, m') - m1 (x₁, b₁, m'))) =
      (1 / 4 : ℝ) * ∑ b₁ : Bool,
        (weightedPhi (bipPB q true b₁ + c * bipS q true b₁) (c * bipM q true b₁) +
          weightedPhi (bipPB q true b₁ - c * bipS q true b₁) (c * bipM q true b₁)) :=
    fun x₁ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      simp only [Fintype.sum_bool, m0, m1]
      have hadd : ∀ s : ℝ, (bipPB q true b₁ + s * c * bipD q x₁ true b₁) / 8 +
          (bipPB q true b₁ + s * c * bipD q (!x₁) true b₁) / 8 =
          (1 / 4 : ℝ) * (bipPB q true b₁ + s * c * bipS q true b₁) := fun _ ↦ by
        rw [bipS_apply]; cases x₁ <;> simp <;> ring
      have hsub : ∀ s : ℝ, (bipPB q true b₁ + s * c * bipD q x₁ true b₁) / 8 -
          (bipPB q true b₁ + s * c * bipD q (!x₁) true b₁) / 8 =
          boolSign x₁ * ((1 / 4 : ℝ) * (s * c * bipM q true b₁)) := fun _ ↦ by
        rw [bipM_apply]; cases x₁ <;> simp <;> ring
      rw [hadd (boolSign (xor x₁ true)), hadd (boolSign (xor x₁ false)),
        hsub (boolSign (xor x₁ true)), hsub (boolSign (xor x₁ false))]
      cases x₁ <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
        boolSign_false, boolSign_true, one_mul, mul_neg, neg_mul, weightedPhi_neg_right,
        weightedPhi_mul_pos (by norm_num : (0 : ℝ) < 1 / 4), sub_eq_add_neg, neg_neg] <;> ring
  rw [Fintype.sum_bool, hrow true, hrow false]; ring

private lemma bipPB_isotropicBox2 {α : ℝ} (y b : Bool) :
    bipPB (isotropicBox2 α) y b = 1 / 2 := by
  simp only [bipPB_apply, isotropicBox2_apply, prBox2_apply, whiteNoise2_apply]
  cases y <;> cases b <;> simp <;> ring

private lemma bipS_isotropicBox2 {α : ℝ} (y b : Bool) :
    bipS (isotropicBox2 α) y b = if y then 0 else boolSign b * (α / 2) := by
  simp only [bipS_apply, bipD_apply, isotropicBox2_apply, prBox2_apply, whiteNoise2_apply,
    boolSign_def]
  cases y <;> cases b <;> simp <;> ring

private lemma bipM_isotropicBox2 {α : ℝ} (y b : Bool) :
    bipM (isotropicBox2 α) y b = if y then boolSign b * (α / 2) else 0 := by
  simp only [bipM_apply, bipD_apply, isotropicBox2_apply, prBox2_apply, whiteNoise2_apply,
    boolSign_def]
  cases y <;> cases b <;> simp <;> ring

/-- Every bipartite isotropic correlation `isotropicBox2 α` satisfies `IsNoSignaling2`. -/
theorem isNoSignaling2_isotropicBox2 (α : ℝ) : IsNoSignaling2 (isotropicBox2 α) := by
  refine ⟨fun x y₁ y₂ a ↦ ?_, fun x₁ x₂ y b ↦ ?_⟩ <;>
    simp only [Fintype.sum_bool, isotropicBox2_apply, prBox2_apply, whiteNoise2_apply]
  · cases x <;> cases y₁ <;> cases y₂ <;> cases a <;> simp <;> ring
  · cases x₁ <;> cases x₂ <;> cases y <;> cases b <;> simp <;> ring

private lemma weightedPhi_iso_pair (α c : ℝ) :
    weightedPhi (1 / 2) (c * (α / 2)) + weightedPhi (1 / 2) (c * -(α / 2)) =
      1 - bitEntropy ((1 + c * α) / 2) := by
  rw [show c * -(α / 2) = -(c * (α / 2)) by ring, weightedPhi_neg_right,
    show (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 by ring,
    show c * (α / 2) = (1 / 2 : ℝ) * (c * α) by ring,
    weightedPhi_mul_pos (by norm_num), weightedPhi_of_ne_zero one_ne_zero, div_one, phiInfo_def]
  ring

private lemma round1_sum_isotropicBox2 {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let P₁ := (bipartiteRACPMF (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
      true ε hε0 hε1).toMeasure
    mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s)) P₁ +
        condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s)) P₁ =
      1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2) := by
  have h1 := bipartiteRACPMF_round1_mi (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
    (isNoSignaling2_isotropicBox2 α) hε0 hε1
  dsimp only at h1 ⊢; rw [h1]
  simp only [Fintype.sum_bool, bipPB_isotropicBox2, bipS_isotropicBox2, bipM_isotropicBox2,
    ↓reduceIte, mul_zero, add_zero, sub_zero, boolSign_false, boolSign_true, one_mul, neg_one_mul]
  rw [show ∀ x y : ℝ, (1 / 2 : ℝ) * (x + x + (y + y)) = y + x by intro x y; ring,
    weightedPhi_iso_pair]

/-- Exact mutual information $I_2(X_1 : G, M')$ at Bob's input $y = \mathrm{false}$ on
`isotropicBox2 α`. -/
theorem mutualInfoBits_bX1_bGuess_bM'_isotropicBox2 {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let P₀ : Measure ProtocolSample2 :=
      (bipartiteRACPMF (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
        false ε hε0 hε1).toMeasure
    mutualInfoBits bX1 (fun s ↦ (bGuess s, bM' s)) P₀ =
      1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2) := by
  have h0 := bipartiteRACPMF_round0_mi (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
    (isNoSignaling2_isotropicBox2 α) hε0 hε1
  dsimp only at h0 ⊢; rw [h0]
  simp only [Fintype.sum_bool, bipPB_isotropicBox2, bipS_isotropicBox2, Bool.false_eq_true,
    ↓reduceIte, boolSign_false, boolSign_true, one_mul, neg_one_mul]
  rw [add_comm]; exact weightedPhi_iso_pair α (1 - 2 * ε)

/-- Exact mutual information $I_2(X_2 : G, M')$ at Bob's input $y = \mathrm{true}$ on
`isotropicBox2 α`. -/
theorem mutualInfoBits_bX2_bGuess_bM'_isotropicBox2 {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let P₁ : Measure ProtocolSample2 :=
      (bipartiteRACPMF (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
        true ε hε0 hε1).toMeasure
    mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s)) P₁ =
      1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2) := by
  set P₁ := (bipartiteRACPMF (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
    true ε hε0 hε1).toMeasure
  have hsum := round1_sum_isotropicBox2 hα0 hα1 hε0 hε1
  have hlo : 1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2) ≤
      mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s)) P₁ := by
    rw [← mutualInfoBits_bX2_bGuess_isotropicBox2 hα0 hα1 hε0 hε1]
    exact mutualInfoBits_comp_right (U := bX2) (V := fun s ↦ (bGuess s, bM' s)) (g := Prod.fst)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable measurable_fst
  have hcmi : 0 ≤ condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s)) P₁ :=
    condMutualInfoBits_nonneg Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  dsimp only at hsum ⊢; linarith

/-- Conditional mutual information $I_2(X_1 : X_2 \mid G, M')$ vanishes at Bob's input
$y = \mathrm{true}$ on `isotropicBox2 α`. -/
theorem condMutualInfoBits_bX1_bX2_bGuess_bM'_isotropicBox2 {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let P₁ : Measure ProtocolSample2 :=
      (bipartiteRACPMF (isotropicBox2 α) (isBipartiteCorr_isotropicBox2 hα0 hα1)
        true ε hε0 hε1).toMeasure
    condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s)) P₁ = 0 := by
  have hsum := round1_sum_isotropicBox2 hα0 hα1 hε0 hε1
  have hmi := mutualInfoBits_bX2_bGuess_bM'_isotropicBox2 hα0 hα1 hε0 hε1
  dsimp only at hsum hmi ⊢; linarith

end UniversalQuadraticCriterion

/-! ### Exact Tsirelson bound threshold, quadratic criterion proof, and local correlations -/

section TsirelsonThreshold

private lemma fPhi_continuous : Continuous fPhi := by
  have heq : fPhi = fun u ↦ -Real.negMulLog (1 + u) - Real.negMulLog (1 - u) := by
    ext u; rw [fPhi_def, Real.negMulLog_def]; ring
  rw [heq]
  exact (Real.continuous_negMulLog.comp (continuous_const.add continuous_id)).neg.sub
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

private lemma one_sub_bitEntropy_midpoint_eq {t : ℝ} :
    1 - bitEntropy ((1 + t) / 2) = fPhi t / (2 * Real.log 2) := by
  rw [← phiInfo_def, phiInfo_eq_fPhi_div]

private lemma fPhi_nonneg {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) : 0 ≤ fPhi t := by
  have h := one_sub_bitEntropy_midpoint_eq (t := t)
  have hlog2 : 0 < Real.log 2 := log_two_pos_bip
  have hle : bitEntropy ((1 + t) / 2) ≤ 1 := by
    rw [bitEntropy_def]; exact Real.qaryEntropyBase_le_one (by decide) (by linarith) (by linarith)
  have hmul : 0 ≤ fPhi t / (2 * Real.log 2) * (2 * Real.log 2) :=
    mul_nonneg (by linarith) (by linarith)
  rwa [div_mul_cancel₀ _ (by linarith)] at hmul

private lemma hasDerivAt_of_eq_bip {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hfg : ∀ u, f u = g u) (hd : f' = g') : HasDerivAt g g' x := by
  have heq : f = g := funext hfg; rwa [← heq, ← hd]

private lemma hasDerivAt_fPhi_bip {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt fPhi (Real.log (1 + t) - Real.log (1 - t)) t := by
  have hx1 : 0 < 1 + t := by linarith
  have hx2 : 0 < 1 - t := by linarith
  have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
  have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
    hasDerivAt_of_eq_bip ((hasDerivAt_const t 1).sub (hasDerivAt_id t)) (fun _ ↦ rfl) (by norm_num)
  have h1 : HasDerivAt (fun u : ℝ ↦ (1 + u) * Real.log (1 + u)) (Real.log (1 + t) + 1) t :=
    hasDerivAt_of_eq_bip (hd1.mul (hd1.log hx1.ne')) (fun _ ↦ rfl) (by field_simp [hx1.ne'])
  have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.log (1 - u)) (-Real.log (1 - t) - 1) t :=
    hasDerivAt_of_eq_bip (hd2.mul (hd2.log hx2.ne')) (fun _ ↦ rfl) (by field_simp [hx2.ne']; ring)
  exact hasDerivAt_of_eq_bip (h1.add h2) (fun u ↦ (fPhi_def u).symm) (by ring)

private lemma hasDerivAt_fPhi_deriv {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
  have hx1 : 0 < 1 + t := by linarith
  have hx2 : 0 < 1 - t := by linarith
  have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
  have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
    hasDerivAt_of_eq_bip ((hasDerivAt_const t 1).sub (hasDerivAt_id t)) (fun _ ↦ rfl) (by norm_num)
  refine hasDerivAt_of_eq_bip ((hd1.log hx1.ne').sub (hd2.log hx2.ne')) (fun _ ↦ rfl) ?_
  rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring]; field_simp [hx1.ne', hx2.ne']; ring

private lemma nonneg_on_Icc_of_second_deriv {f f' f'' : ℝ → ℝ} (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (hf : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f' (f'' x) x)
    (hnn : ∀ x ∈ Set.Ioo (0 : ℝ) t, 0 ≤ f'' x) : 0 ≤ f t := by
  rcases eq_or_lt_of_le ht0 with rfl | _
  · simp [hf0]
  · have hm : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (g' x) x) →
        (∀ x ∈ Set.Ioo (0 : ℝ) t, 0 ≤ g' x) → ∀ x ∈ Set.Icc (0 : ℝ) t, g 0 ≤ g x := by
      intro g g' hg hgnn x hx
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun y hy ↦ (hg y hy).continuousAt.continuousWithinAt) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
        ⟨le_rfl, ht0⟩ hx hx.1
      · rw [interior_Icc] at hy
        exact (hg y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hy; rw [(hg y ⟨hy.1.le, hy.2.le⟩).deriv]; exact hgnn y hy
    have hf'nn : ∀ x ∈ Set.Ioo (0 : ℝ) t, 0 ≤ f' x := fun x hx ↦ by
      have h := hm hf' hnn x ⟨hx.1.le, hx.2.le⟩; rwa [hf'0] at h
    have h := hm hf hf'nn t ⟨ht0, le_rfl⟩; rwa [hf0] at h

private lemma fPhi_sub_quadratic_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ t * (Real.log (1 + t) - Real.log (1 - t)) - 2 * fPhi t := by
  let F : ℝ → ℝ := fun x ↦ x * (Real.log (1 + x) - Real.log (1 - x)) - 2 * fPhi x
  let F' : ℝ → ℝ := fun x ↦ 2 * x / (1 - x ^ 2) - (Real.log (1 + x) - Real.log (1 - x))
  refine nonneg_on_Icc_of_second_deriv (f := F) (f' := F')
    (f'' := fun x ↦ 4 * x ^ 2 / (1 - x ^ 2) ^ 2) (by simp [F]) (by simp [F']) ht0 ?_ ?_ ?_
  · intro x hx; have hx1 := hx.2.trans_lt ht1; have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1]
    refine hasDerivAt_of_eq_bip (((hasDerivAt_id x).mul
      (hasDerivAt_fPhi_deriv (by linarith [hx.1]) hx1)).sub
      ((hasDerivAt_fPhi_bip (by linarith [hx.1]) hx1).const_mul (2 : ℝ))) (fun _ ↦ rfl) ?_
    dsimp [F']; field_simp [hsq]; ring
  · intro x hx; have hx1 := hx.2.trans_lt ht1; have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1]
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 x :=
      hasDerivAt_of_eq_bip ((hasDerivAt_id x).const_mul 2) (fun _ ↦ rfl) (by ring)
    have hsqd : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
      hasDerivAt_of_eq_bip (hasDerivAt_pow 2 x) (fun _ ↦ rfl) (by simp)
    have hd : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-(2 * x)) x :=
      hasDerivAt_of_eq_bip ((hasDerivAt_const x 1).sub hsqd) (fun _ ↦ rfl) (by ring)
    refine hasDerivAt_of_eq_bip ((h2.div hd hsq).sub
      (hasDerivAt_fPhi_deriv (by linarith [hx.1]) hx1)) (fun _ ↦ rfl) ?_
    field_simp [hsq]; ring
  · intro x hx; have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2.trans ht1]
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg x)) (sq_nonneg _)

private lemma fPhi_mul_le_sq_mul {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : fPhi (α * c) ≤ α ^ 2 * fPhi c := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos; · simp
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos; · simp
  have hh_mono : MonotoneOn (fun x : ℝ ↦ fPhi x / x ^ 2) (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun x hx ↦ ContinuousAt.continuousWithinAt
        (fPhi_continuous.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx.1.ne')))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioo] at hx
      exact ((hasDerivAt_fPhi_bip (by linarith [hx.1]) hx.2).div (hasDerivAt_pow 2 x)
        (pow_ne_zero 2 hx.1.ne')).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hx; have hx0 : x ≠ 0 := hx.1.ne'
      have hd := (hasDerivAt_fPhi_bip (by linarith [hx.1]) hx.2).div (hasDerivAt_pow 2 x)
        (pow_ne_zero 2 hx0)
      change 0 ≤ deriv (fPhi / fun u : ℝ ↦ u ^ 2) x
      rw [hd.deriv, Nat.cast_ofNat, show ((Real.log (1 + x) - Real.log (1 - x)) * x ^ 2 -
          fPhi x * (2 * x ^ (2 - 1))) / (x ^ 2) ^ 2 =
          (x * (Real.log (1 + x) - Real.log (1 - x)) - 2 * fPhi x) / x ^ 3 by
        field_simp [hx0]; ring]
      exact div_nonneg (fPhi_sub_quadratic_ge hx.1.le hx.2) (pow_nonneg hx.1.le 3)
  have hlt1 : ∀ {y : ℝ}, 0 < y → y < 1 → fPhi (α * y) ≤ α ^ 2 * fPhi y := fun {y} hy0 hy1 ↦ by
    have hαy0 := mul_pos hα_pos hy0; have hαy_le : α * y ≤ y := mul_le_of_le_one_left hy0.le hα1
    have hle := hh_mono ⟨hαy0, hαy_le.trans_lt hy1⟩ ⟨hy0, hy1⟩ hαy_le
    dsimp only at hle; rw [div_le_div_iff₀ (pow_pos hαy0 2) (pow_pos hy0 2)] at hle
    nlinarith [pow_pos hy0 2, show (α * y) ^ 2 = α ^ 2 * y ^ 2 by ring]
  rcases eq_or_lt_of_le hc1 with rfl | hc_lt
  · refine le_of_tendsto_of_tendsto ((fPhi_continuous.comp (continuous_const.mul
        continuous_id)).continuousWithinAt (s := Set.Iio 1))
      ((continuous_const.mul fPhi_continuous).continuousWithinAt (s := Set.Iio 1)) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with y hy
    exact hlt1 hy.1 hy.2
  · exact hlt1 hc_pos hc_lt

private lemma fPhi_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : t ^ 2 ≤ fPhi t := by
  let F : ℝ → ℝ := fun x ↦ fPhi x - x ^ 2
  suffices 0 ≤ F t by dsimp [F] at this; linarith
  refine nonneg_on_Icc_of_second_deriv (f := F)
    (f' := fun x ↦ (Real.log (1 + x) - Real.log (1 - x)) - 2 * x)
    (f'' := fun x ↦ 2 * x ^ 2 / (1 - x ^ 2)) (by simp [F]) (by simp) ht0 ?_ ?_ ?_
  · intro x hx
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
      hasDerivAt_of_eq_bip (hasDerivAt_pow 2 x) (fun _ ↦ rfl) (by simp)
    exact hasDerivAt_of_eq_bip ((hasDerivAt_fPhi_bip (by linarith [hx.1])
      (hx.2.trans_lt ht1)).sub hsq) (fun _ ↦ rfl) rfl
  · intro x hx; have hx1 := hx.2.trans_lt ht1; have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1]
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 x :=
      hasDerivAt_of_eq_bip ((hasDerivAt_id x).const_mul 2) (fun _ ↦ rfl) (by ring)
    refine hasDerivAt_of_eq_bip ((hasDerivAt_fPhi_deriv (by linarith [hx.1]) hx1).sub h2)
      (fun _ ↦ rfl) (by field_simp [hsq]; ring)
  · intro x hx; have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2.trans ht1]
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg x)) hden.le

private lemma fPhi_le_poly_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    fPhi t ≤ t ^ 2 + t ^ 4 / 4 := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2 + x ^ 4 / 4 - fPhi x
  suffices 0 ≤ F t by dsimp [F] at this; linarith
  refine nonneg_on_Icc_of_second_deriv (f := F)
    (f' := fun x ↦ 2 * x + x ^ 3 - (Real.log (1 + x) - Real.log (1 - x)))
    (f'' := fun x ↦ 2 + 3 * x ^ 2 - 2 / (1 - x ^ 2)) (by simp [F]) (by simp) ht0 ?_ ?_ ?_
  · intro x hx
    have hp1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
      hasDerivAt_of_eq_bip (hasDerivAt_pow 2 x) (fun _ ↦ rfl) (by simp)
    have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 4) (x ^ 3) x :=
      hasDerivAt_of_eq_bip ((hasDerivAt_pow 4 x).div_const 4) (fun _ ↦ rfl) (by simp)
    exact hasDerivAt_of_eq_bip ((hp1.add hp2).sub
      (hasDerivAt_fPhi_bip (by linarith [hx.1]) (by linarith [hx.2, ht1]))) (fun _ ↦ rfl) rfl
  · intro x hx
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 x :=
      hasDerivAt_of_eq_bip ((hasDerivAt_id x).const_mul 2) (fun _ ↦ rfl) (by ring)
    have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x :=
      hasDerivAt_of_eq_bip (hasDerivAt_pow 3 x) (fun _ ↦ rfl) (by simp)
    exact hasDerivAt_of_eq_bip ((h2.add h3).sub
      (hasDerivAt_fPhi_deriv (by linarith [hx.1]) (by linarith [hx.2, ht1]))) (fun _ ↦ rfl) rfl
  · intro x hx; have hxh : x ≤ 1 / 2 := hx.2.le.trans ht1
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
    rw [sub_nonneg, div_le_iff₀ hden]
    nlinarith [sq_nonneg x, show x ^ 2 ≤ 1 / 4 by nlinarith [hx.1]]

/-- **Tsirelson bound upper threshold from bipartite $\mathcal{IC}$**: any bipartite isotropic
correlation with $\alpha > 1 / \sqrt{2}$ (i.e., CHSH $> \beta_Q$) violates both the original and
repaired bipartite $\mathcal{IC}$ inequalities for a suitably noisy binary symmetric channel. -/
theorem tsirelson_iff_bipartiteIC_upper {α : ℝ} (hα : 1 / Real.sqrt 2 < α) (hα1 : α ≤ 1) :
    ∃ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1 / 2),
      2 * (1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2)) >
        infoCapacity (binarySymmetricChannel ε h0 (h1.le.trans (by norm_num))) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hα0 : 0 < α := lt_trans (div_pos one_pos hsqrt) hα
  have hη : 0 < 2 * α ^ 2 - 1 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [div_pos one_pos hsqrt]
  set η := 2 * α ^ 2 - 1; set c := min (1 / 2 : ℝ) η
  have hc_pos : 0 < c := lt_min (by norm_num) hη
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _; have hc_le_η : c ≤ η := min_le_right _ _
  set ε := (1 - c) / 2
  refine ⟨ε, by dsimp [ε]; linarith, by dsimp [ε]; linarith, ?_⟩
  have hlow := fPhi_sq_le (mul_nonneg hα0.le hc_pos.le)
    ((mul_le_of_le_one_left hc_pos.le hα1).trans_lt (hc_le_half.trans_lt (by norm_num)))
  have hup := fPhi_le_poly_half hc_pos.le hc_le_half
  have hstrict : fPhi c < 2 * fPhi (α * c) := by
    have hrem : c ^ 4 / 4 < η * c ^ 2 := by
      have h14 : c ^ 2 / 4 < η := by nlinarith
      nlinarith [sq_pos_of_pos hc_pos]
    nlinarith [show 2 * (α * c) ^ 2 = (1 + η) * c ^ 2 by dsimp [η]; ring]
  have hlhs : 1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2) = fPhi (α * c) / (2 * Real.log 2) := by
    rw [show 1 - 2 * ε = c by dsimp [ε]; ring, mul_comm c α]; exact one_sub_bitEntropy_midpoint_eq
  have hrhs : infoCapacity (binarySymmetricChannel ε (by dsimp [ε]; linarith)
      ((show ε < 1 / 2 by dsimp [ε]; linarith).le.trans (by norm_num))) =
      fPhi c / (2 * Real.log 2) := by
    rw [infoCapacity_binarySymmetricChannel, ← bitEntropy_def, ← bitEntropy_one_sub,
      show 1 - ε = (1 + c) / 2 by dsimp [ε]; ring]
    exact one_sub_bitEntropy_midpoint_eq
  have hlog2 : 0 < Real.log 2 := log_two_pos_bip
  rw [hlhs, hrhs, gt_iff_lt, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Tsirelson bound lower threshold from bipartite $\mathcal{IC}$**: any bipartite isotropic
correlation with $0 \le \alpha \le 1 / \sqrt{2}$ (i.e., CHSH $\le \beta_Q$) satisfies the
bipartite $\mathcal{IC}$ criterion for every binary symmetric channel $\varepsilon \in [0, 1]$. -/
theorem tsirelson_iff_bipartiteIC_lower {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / Real.sqrt 2) :
    ∀ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
      2 * (1 - bitEntropy ((1 + (1 - 2 * ε) * α) / 2)) ≤
        infoCapacity (binarySymmetricChannel ε h0 h1) := by
  intro ε h0 h1; set c := 1 - 2 * ε
  have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hα1 : α ≤ 1 := hα.trans (by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
  have hα_sq : 2 * α ^ 2 ≤ 1 := by
    have hsq := sq_le_sq' (by linarith) hα
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
  have hsym_mono := fPhi_mul_le_sq_mul hα0 hα1 (abs_nonneg c) hc_abs
  have hf_eq1 : fPhi (c * α) = fPhi (α * |c|) := by
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc, mul_comm c α]
    · rw [abs_of_nonpos hc, show α * (-c) = -(c * α) by ring, fPhi_neg]
  have hf_eq2 : fPhi c = fPhi |c| := by
    rcases le_total 0 c with hc | hc <;> [rw [abs_of_nonneg hc]; rw [abs_of_nonpos hc, ← fPhi_neg]]
  have hf_nn : 0 ≤ fPhi |c| := fPhi_nonneg (by linarith [abs_nonneg c]) hc_abs
  have hbound : 2 * fPhi (c * α) ≤ fPhi c := by
    rw [hf_eq1, hf_eq2]; nlinarith [mul_le_mul_of_nonneg_right hα_sq hf_nn]
  have hrhs : infoCapacity (binarySymmetricChannel ε h0 h1) = fPhi c / (2 * Real.log 2) := by
    rw [infoCapacity_binarySymmetricChannel, ← bitEntropy_def, ← bitEntropy_one_sub,
      show 1 - ε = (1 + c) / 2 by dsimp [c]; ring]
    exact one_sub_bitEntropy_midpoint_eq
  have hlog2 : 0 < Real.log 2 := log_two_pos_bip
  rw [one_sub_bitEntropy_midpoint_eq, hrhs, mul_div_assoc']
  exact div_le_div_of_nonneg_right hbound (by positivity)

/-- **Exact bipartite $\mathcal{IC}$ equivalence on `isotropicBox2 α`**: for $0 \le \alpha \le 1$,
`isotropicBox2 α` satisfies `BipartiteProtocolIC` (both Eq. (6) and repaired Eq. (7) across all
$\varepsilon \in [0, 1]$) if and only if $\alpha \le 1 / \sqrt{2}$ (equivalently
$\beta(\mathrm{iso}_\alpha) \le \beta_Q$). -/
theorem bipartiteProtocolIC_isotropicBox2_iff {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {hq : IsBipartiteCorr (isotropicBox2 α)} :
    BipartiteProtocolIC (isotropicBox2 α) hq ↔ α ≤ 1 / Real.sqrt 2 := by
  constructor
  · intro hic; by_contra hlt; rw [not_le] at hlt
    obtain ⟨ε, h0, h1, hgt⟩ := tsirelson_iff_bipartiteIC_upper hlt hα1
    have h1le : ε ≤ 1 := h1.le.trans (by norm_num)
    have hle := ((bipartiteProtocolIC_iff _ hq).mp hic ε h0 h1le).1
    have hc0 := congrArg (fun p : PMF ProtocolSample2 ↦ mutualInfoBits bX1 bGuess p.toMeasure)
      (bipartiteRACPMF_congr hq (isBipartiteCorr_isotropicBox2 hα0 hα1) rfl false ε h0 h1le)
    have hc1 := congrArg (fun p : PMF ProtocolSample2 ↦ mutualInfoBits bX2 bGuess p.toMeasure)
      (bipartiteRACPMF_congr hq (isBipartiteCorr_isotropicBox2 hα0 hα1) rfl true ε h0 h1le)
    rw [hc0, hc1, mutualInfoBits_bX1_bGuess_isotropicBox2 hα0 hα1 h0 h1le,
      mutualInfoBits_bX2_bGuess_isotropicBox2 hα0 hα1 h0 h1le] at hle; linarith
  · intro hα ε h0 h1
    have hbd := tsirelson_iff_bipartiteIC_lower hα0 hα ε h0 h1
    rw [bipartiteRACPMF_congr hq (isBipartiteCorr_isotropicBox2 hα0 hα1) rfl false ε h0 h1,
      bipartiteRACPMF_congr hq (isBipartiteCorr_isotropicBox2 hα0 hα1) rfl true ε h0 h1]
    constructor
    · rw [mutualInfoBits_bX1_bGuess_isotropicBox2 hα0 hα1 h0 h1,
        mutualInfoBits_bX2_bGuess_isotropicBox2 hα0 hα1 h0 h1]; linarith
    · rw [mutualInfoBits_bX1_bGuess_bM'_isotropicBox2 hα0 hα1 h0 h1,
        mutualInfoBits_bX2_bGuess_bM'_isotropicBox2 hα0 hα1 h0 h1,
        condMutualInfoBits_bX1_bX2_bGuess_bM'_isotropicBox2 hα0 hα1 h0 h1, add_zero]; linarith

private lemma fPhi_abs_eq_bip (x : ℝ) : fPhi |x| = fPhi x := by
  rcases le_total 0 x with hx | hx <;> [rw [abs_of_nonneg hx]; rw [abs_of_nonpos hx, fPhi_neg]]

private lemma weightedPhi_le_quadTerm_mul_phiInfo {w u c : ℝ} (hw : 0 ≤ w) (hu : |u| ≤ w)
    (hc : |c| ≤ 1) : weightedPhi w (c * u) ≤ quadTerm w u * phiInfo c := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos; · simp
  rw [weightedPhi_of_ne_zero hw_pos.ne', quadTerm_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hw_pos.ne')]
  have hr0 : 0 ≤ |u| / w := div_nonneg (abs_nonneg u) hw
  have hf : fPhi (c * u / w) = fPhi ((|u| / w) * |c|) := by
    rw [← fPhi_abs_eq_bip (c * u / w), ← fPhi_abs_eq_bip ((|u| / w) * |c|),
      abs_div, abs_mul, abs_of_pos hw_pos, abs_mul, abs_of_nonneg hr0, abs_abs]
    congr 1; ring
  have hmono := fPhi_mul_le_sq_mul hr0 (div_le_one_of_le₀ hu hw) (abs_nonneg c) hc
  rw [fPhi_abs_eq_bip c] at hmono; rw [phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div, hf]
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos (by norm_num) log_two_pos_bip
  have hmul : w * fPhi ((|u| / w) * |c|) ≤ (u ^ 2 / w) * fPhi c :=
    (mul_le_mul_of_nonneg_left hmono hw_pos.le).trans_eq
      (by rw [div_pow, sq_abs]; field_simp [hw_pos.ne'])
  rw [show w * (fPhi ((|u| / w) * |c|) / (2 * Real.log 2)) =
      (w * fPhi ((|u| / w) * |c|)) / (2 * Real.log 2) by ring,
    show u ^ 2 / w * (fPhi c / (2 * Real.log 2)) =
      ((u ^ 2 / w) * fPhi c) / (2 * Real.log 2) by ring]
  exact div_le_div_of_nonneg_right hmul hlog2.le

private lemma round1_weightedPhi_pair_le {w S M c : ℝ} (hw : 0 ≤ w)
    (hSM : |S| + |M| ≤ w) (hc : |c| ≤ 1) :
    weightedPhi (w + c * S) (c * M) + weightedPhi (w - c * S) (c * M) ≤
      (quadTerm (w + S) M + quadTerm (w - S) M) * phiInfo c := by
  have hcs_abs : |c * S| ≤ |S| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg S) hc
  have h1 := weightedPhi_le_quadTerm_mul_phiInfo (w := w + c * S) (u := M)
    (by linarith [neg_le_abs (c * S), abs_nonneg M]) (by linarith [neg_le_abs (c * S)]) hc
  have h2 := weightedPhi_le_quadTerm_mul_phiInfo (w := w - c * S) (u := M)
    (by linarith [le_abs_self (c * S), abs_nonneg M]) (by linarith [le_abs_self (c * S)]) hc
  rcases eq_or_ne M 0 with rfl | hM_ne; · simp
  have hS_lt_w : |S| < w := by linarith [abs_pos.mpr hM_ne]
  have hwp_s : 0 < w + S := by linarith [neg_le_abs S]
  have hwm_s : 0 < w - S := by linarith [le_abs_self S]
  have hwp_c : 0 < w + c * S := by linarith [neg_le_abs (c * S)]
  have hwm_c : 0 < w - c * S := by linarith [le_abs_self (c * S)]
  have hq_le : quadTerm (w + c * S) M + quadTerm (w - c * S) M ≤
      quadTerm (w + S) M + quadTerm (w - S) M := by
    rw [quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hwp_c.ne'),
      quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hwm_c.ne'),
      quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hwp_s.ne'),
      quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hwm_s.ne'),
      show M ^ 2 / (w + c * S) + M ^ 2 / (w - c * S) = 2 * M ^ 2 * w / (w ^ 2 - c ^ 2 * S ^ 2) by
        have hne : w ^ 2 - c ^ 2 * S ^ 2 ≠ 0 := by nlinarith [mul_pos hwp_c hwm_c]
        field_simp [hwp_c.ne', hwm_c.ne', hne]; ring,
      show M ^ 2 / (w + S) + M ^ 2 / (w - S) = 2 * M ^ 2 * w / (w ^ 2 - S ^ 2) by
        have hne : w ^ 2 - S ^ 2 ≠ 0 := by nlinarith [mul_pos hwp_s hwm_s]
        field_simp [hwp_s.ne', hwm_s.ne', hne]; ring]
    refine div_le_div_of_nonneg_left (by positivity) (by nlinarith [mul_pos hwp_s hwm_s]) ?_
    obtain ⟨_, _⟩ := abs_le.mp hc; nlinarith [sq_nonneg S, show c ^ 2 ≤ 1 by nlinarith]
  have hmul := mul_le_mul_of_nonneg_right hq_le (phiInfo_nonneg hc); linarith

/-- **Universal quadratic sufficiency criterion for bipartite $\mathcal{IC}$**: for ANY valid
no-signaling bipartite correlation `q`, if `bipQuadFunctional q ≤ 1`, then `q` satisfies
`BipartiteProtocolIC` (both Eq. (6) and repaired Eq. (7) across every BSC flip rate
$\varepsilon \in [0, 1]$). -/
theorem bipartiteProtocolIC_of_bipQuadFunctional_le_one {q : BinaryBipartiteCorr}
    (hq : IsBipartiteCorr q) (hns : IsNoSignaling2 q) (hquad : bipQuadFunctional q ≤ 1) :
    BipartiteProtocolIC q hq := by
  rw [bipartiteProtocolIC_iff]
  intro ε h0 h1; set c := 1 - 2 * ε
  have hc : |c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr0 := bipartiteRACPMF_round0_mi q hq hns h0 h1
  have hr1 := bipartiteRACPMF_round1_mi q hq hns h0 h1; dsimp only at hr0 hr1
  have hle0 : (∑ b0 : Bool, weightedPhi (bipPB q false b0) (c * bipS q false b0)) ≤
      (∑ b0 : Bool, quadTerm (bipPB q false b0) (bipS q false b0)) * phiInfo c := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b0 _ ↦ weightedPhi_le_quadTerm_mul_phiInfo
      (add_nonneg (hq.1 false false false b0) (hq.1 false false true b0))
      (by linarith [bipS_M_abs_le_bipPB hq hns false b0, abs_nonneg (bipM q false b0)]) hc
  have hle1 : ((1 / 2 : ℝ) * ∑ b1 : Bool,
        (weightedPhi (bipPB q true b1 + c * bipS q true b1) (c * bipM q true b1) +
          weightedPhi (bipPB q true b1 - c * bipS q true b1) (c * bipM q true b1))) ≤
      ((1 / 2 : ℝ) * ∑ b1 : Bool,
        (quadTerm (bipPB q true b1 + bipS q true b1) (bipM q true b1) +
          quadTerm (bipPB q true b1 - bipS q true b1) (bipM q true b1))) * phiInfo c := by
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b1 _ ↦ round1_weightedPhi_pair_le
      (add_nonneg (hq.1 false true false b1) (hq.1 false true true b1))
      (bipS_M_abs_le_bipPB hq hns true b1) hc) (by norm_num)
  have h7 : mutualInfoBits bX1 (fun s ↦ (bGuess s, bM' s))
        (bipartiteRACPMF q hq false ε h0 h1).toMeasure +
      mutualInfoBits bX2 (fun s ↦ (bGuess s, bM' s))
        (bipartiteRACPMF q hq true ε h0 h1).toMeasure +
      condMutualInfoBits bX1 bX2 (fun s ↦ (bGuess s, bM' s))
        (bipartiteRACPMF q hq true ε h0 h1).toMeasure ≤
      infoCapacity (binarySymmetricChannel ε h0 h1) := by
    rw [← phiInfo_eq_infoCapacity_bsc h0 h1, hr0, add_assoc, hr1]
    have hphi_nn : 0 ≤ phiInfo c := phiInfo_nonneg hc
    have hmul : bipQuadFunctional q * phiInfo c ≤ phiInfo c := by nlinarith
    rw [bipQuadFunctional_def] at hmul; linarith
  exact ⟨repaired_eq7_implies_eq6 h0 h1 h7, h7⟩

private lemma quadTerm_mul_nonneg {θ : ℝ} (_hθ : 0 ≤ θ) (w u : ℝ) :
    quadTerm (θ * w) (θ * u) = θ * quadTerm w u := by
  by_cases hθ0 : θ = 0; · simp [hθ0]
  by_cases hw0 : w = 0; · simp [hw0]
  have hpw : θ * w ≠ 0 := mul_ne_zero hθ0 hw0
  rw [quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hpw),
    quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hw0)]; field_simp [hθ0, hw0]

private lemma quadTerm_add_le {w₁ w₂ u₁ u₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hu₁ : |u₁| ≤ w₁) (hu₂ : |u₂| ≤ w₂) :
    quadTerm (w₁ + w₂) (u₁ + u₂) ≤ quadTerm w₁ u₁ + quadTerm w₂ u₂ := by
  by_cases hw1 : w₁ = 0; · subst hw1; obtain rfl : u₁ = 0 := abs_nonpos_iff.mp hu₁; simp
  by_cases hw2 : w₂ = 0; · subst hw2; obtain rfl : u₂ = 0 := abs_nonpos_iff.mp hu₂; simp
  have hw1_pos : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm hw1)
  have hw2_pos : 0 < w₂ := lt_of_le_of_ne hw₂ (Ne.symm hw2)
  have hsum_pos : 0 < w₁ + w₂ := add_pos hw1_pos hw2_pos
  rw [quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hsum_pos.ne'),
    quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hw1),
    quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hw2), div_le_iff₀ hsum_pos]
  have hid : (u₁ ^ 2 / w₁ + u₂ ^ 2 / w₂) * (w₁ + w₂) - (u₁ + u₂) ^ 2 =
      (u₁ * w₂ - u₂ * w₁) ^ 2 / (w₁ * w₂) := by field_simp [hw1, hw2]; ring
  have hnn : 0 ≤ (u₁ * w₂ - u₂ * w₁) ^ 2 / (w₁ * w₂) :=
    div_nonneg (sq_nonneg _) (mul_pos hw1_pos hw2_pos).le
  linarith

/-- Convexity (joint subadditivity / Cauchy–Schwarz) of `quadTerm` on $|u_i| \le w_i$. -/
theorem quadTerm_convex {θ₁ θ₂ w₁ w₂ u₁ u₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hu₁ : |u₁| ≤ w₁) (hu₂ : |u₂| ≤ w₂) :
    quadTerm (θ₁ * w₁ + θ₂ * w₂) (θ₁ * u₁ + θ₂ * u₂) ≤
      θ₁ * quadTerm w₁ u₁ + θ₂ * quadTerm w₂ u₂ := by
  have h1 : |θ₁ * u₁| ≤ θ₁ * w₁ := by
    rw [abs_mul, abs_of_nonneg hθ₁]; exact mul_le_mul_of_nonneg_left hu₁ hθ₁
  have h2 : |θ₂ * u₂| ≤ θ₂ * w₂ := by
    rw [abs_mul, abs_of_nonneg hθ₂]; exact mul_le_mul_of_nonneg_left hu₂ hθ₂
  exact (quadTerm_add_le (mul_nonneg hθ₁ hw₁) (mul_nonneg hθ₂ hw₂) h1 h2).trans_eq
    (by rw [quadTerm_mul_nonneg hθ₁, quadTerm_mul_nonneg hθ₂])

private lemma bipQuadFunctional_add_le_scaled {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {q₁ q₂ : BinaryBipartiteCorr} (hq1_nn : ∀ x y a b, 0 ≤ q₁ x y a b)
    (hns1 : ∀ x y b, q₁ x y false b + q₁ x y true b = bipPB q₁ y b)
    (hq2_nn : ∀ x y a b, 0 ≤ q₂ x y a b)
    (hns2 : ∀ x y b, q₂ x y false b + q₂ x y true b = bipPB q₂ y b) :
    bipQuadFunctional (fun x y a b ↦ θ₁ * q₁ x y a b + θ₂ * q₂ x y a b) ≤
      θ₁ * bipQuadFunctional q₁ + θ₂ * bipQuadFunctional q₂ := by
  have hsm₁ := bipS_M_abs_le_of_bounds q₁ hq1_nn hns1
  have hsm₂ := bipS_M_abs_le_of_bounds q₂ hq2_nn hns2
  have hw₁ : ∀ y b, 0 ≤ bipPB q₁ y b := fun y b ↦
    add_nonneg (hq1_nn false y false b) (hq1_nn false y true b)
  have hw₂ : ∀ y b, 0 ≤ bipPB q₂ y b := fun y b ↦
    add_nonneg (hq2_nn false y false b) (hq2_nn false y true b)
  let q : BinaryBipartiteCorr := fun x y a b ↦ θ₁ * q₁ x y a b + θ₂ * q₂ x y a b
  have hpb : ∀ y b, bipPB q y b = θ₁ * bipPB q₁ y b + θ₂ * bipPB q₂ y b := fun _ _ ↦ by
    simp only [bipPB_apply, q]; ring
  have hS : ∀ y b, bipS q y b = θ₁ * bipS q₁ y b + θ₂ * bipS q₂ y b := fun _ _ ↦ by
    simp only [bipS_apply, bipD_apply, q]; ring
  have hM : ∀ y b, bipM q y b = θ₁ * bipM q₁ y b + θ₂ * bipM q₂ y b := fun _ _ ↦ by
    simp only [bipM_apply, bipD_apply, q]; ring
  have h0 : (∑ b0 : Bool, quadTerm (bipPB q false b0) (bipS q false b0)) ≤
      θ₁ * (∑ b0 : Bool, quadTerm (bipPB q₁ false b0) (bipS q₁ false b0)) +
      θ₂ * (∑ b0 : Bool, quadTerm (bipPB q₂ false b0) (bipS q₂ false b0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b0 _ ↦ ?_; rw [hpb false b0, hS false b0]
    exact quadTerm_convex hθ₁ hθ₂ (hw₁ false b0) (hw₂ false b0)
      (by linarith [hsm₁ false b0, abs_nonneg (bipM q₁ false b0)])
      (by linarith [hsm₂ false b0, abs_nonneg (bipM q₂ false b0)])
  have h1 : (∑ b1 : Bool,
        (quadTerm (bipPB q true b1 + bipS q true b1) (bipM q true b1) +
          quadTerm (bipPB q true b1 - bipS q true b1) (bipM q true b1))) ≤
      θ₁ * (∑ b1 : Bool,
        (quadTerm (bipPB q₁ true b1 + bipS q₁ true b1) (bipM q₁ true b1) +
          quadTerm (bipPB q₁ true b1 - bipS q₁ true b1) (bipM q₁ true b1))) +
      θ₂ * (∑ b1 : Bool,
        (quadTerm (bipPB q₂ true b1 + bipS q₂ true b1) (bipM q₂ true b1) +
          quadTerm (bipPB q₂ true b1 - bipS q₂ true b1) (bipM q₂ true b1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b1 _ ↦ ?_
    have hs1 := hsm₁ true b1; have hs2 := hsm₂ true b1
    have hp1 := quadTerm_convex hθ₁ hθ₂ (w₁ := bipPB q₁ true b1 + bipS q₁ true b1)
      (w₂ := bipPB q₂ true b1 + bipS q₂ true b1) (u₁ := bipM q₁ true b1) (u₂ := bipM q₂ true b1)
      (by linarith [hw₁ true b1, neg_le_abs (bipS q₁ true b1), abs_nonneg (bipM q₁ true b1)])
      (by linarith [hw₂ true b1, neg_le_abs (bipS q₂ true b1), abs_nonneg (bipM q₂ true b1)])
      (by linarith [neg_le_abs (bipS q₁ true b1)]) (by linarith [neg_le_abs (bipS q₂ true b1)])
    have hm1 := quadTerm_convex hθ₁ hθ₂ (w₁ := bipPB q₁ true b1 - bipS q₁ true b1)
      (w₂ := bipPB q₂ true b1 - bipS q₂ true b1) (u₁ := bipM q₁ true b1) (u₂ := bipM q₂ true b1)
      (by linarith [hw₁ true b1, le_abs_self (bipS q₁ true b1), abs_nonneg (bipM q₁ true b1)])
      (by linarith [hw₂ true b1, le_abs_self (bipS q₂ true b1), abs_nonneg (bipM q₂ true b1)])
      (by linarith [le_abs_self (bipS q₁ true b1)]) (by linarith [le_abs_self (bipS q₂ true b1)])
    rw [show bipPB q true b1 + bipS q true b1 =
        θ₁ * (bipPB q₁ true b1 + bipS q₁ true b1) + θ₂ * (bipPB q₂ true b1 + bipS q₂ true b1) by
      rw [hpb, hS]; ring, show bipPB q true b1 - bipS q true b1 =
        θ₁ * (bipPB q₁ true b1 - bipS q₁ true b1) + θ₂ * (bipPB q₂ true b1 - bipS q₂ true b1) by
      rw [hpb, hS]; ring, hM true b1]; linarith
  rw [bipQuadFunctional_def q, bipQuadFunctional_def q₁, bipQuadFunctional_def q₂]; linarith

/-- Convexity of `bipQuadFunctional` on valid no-signaling bipartite correlations. -/
theorem bipQuadFunctional_convex {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {q₁ q₂ : BinaryBipartiteCorr} (hq₁ : IsBipartiteCorr q₁) (hns₁ : IsNoSignaling2 q₁)
    (hq₂ : IsBipartiteCorr q₂) (hns₂ : IsNoSignaling2 q₂) :
    bipQuadFunctional (fun x y a b ↦ θ₁ * q₁ x y a b + θ₂ * q₂ x y a b) ≤
      θ₁ * bipQuadFunctional q₁ + θ₂ * bipQuadFunctional q₂ :=
  bipQuadFunctional_add_le_scaled hθ₁ hθ₂ hq₁.1 (bipPB_eq_of_isNoSignaling2 hns₁)
    hq₂.1 (bipPB_eq_of_isNoSignaling2 hns₂)

/-- Finite convex combination bound for `bipQuadFunctional` over any `Finset`. -/
theorem bipQuadFunctional_finset_convex {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (q : ι → BinaryBipartiteCorr) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hq : ∀ i ∈ s, IsBipartiteCorr (q i)) (hns : ∀ i ∈ s, IsNoSignaling2 (q i)) :
    bipQuadFunctional (fun x y a b ↦ ∑ i ∈ s, w i * q i x y a b) ≤
      ∑ i ∈ s, w i * bipQuadFunctional (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bipQuadFunctional_def]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hw_t : ∀ i ∈ t, 0 ≤ w i := fun i hi ↦ hw0 i (Finset.mem_insert_of_mem hi)
    have hq_t : ∀ i ∈ t, IsBipartiteCorr (q i) := fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)
    have hns_t : ∀ i ∈ t, IsNoSignaling2 (q i) := fun i hi ↦ hns i (Finset.mem_insert_of_mem hi)
    let S : BinaryBipartiteCorr := fun x y a₁ b ↦ ∑ i ∈ t, w i * q i x y a₁ b
    have heq : (fun x y a₁ b ↦ ∑ i ∈ insert a t, w i * q i x y a₁ b) =
        fun x y a₁ b ↦ w a * q a x y a₁ b + 1 * S x y a₁ b := by
      ext x y a₁ b; simp [Finset.sum_insert hat, S]
    have hadd := bipQuadFunctional_add_le_scaled (hw0 a (Finset.mem_insert_self a t)) zero_le_one
      (q₁ := q a) (q₂ := S) (hq a (Finset.mem_insert_self a t)).1
      (bipPB_eq_of_isNoSignaling2 (hns a (Finset.mem_insert_self a t)))
      (fun x y a₁ b ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_t i hi) ((hq_t i hi).1 x y a₁ b))
      (fun x y b ↦ by
        simp only [S, bipPB_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have h := bipPB_eq_of_isNoSignaling2 (hns_t i hi) x y b
        rw [bipPB_apply] at h; rw [← mul_add, h, mul_add])
    have hih := ih hw_t hq_t hns_t; rw [heq]; linarith

/-- Every deterministic local bipartite strategy satisfies `IsNoSignaling2`. -/
theorem isNoSignaling2_detBipartiteCorr (fa0 fa1 fb0 fb1 : Bool) :
    IsNoSignaling2 (detBipartiteCorr fa0 fa1 fb0 fb1) := by
  refine ⟨fun x y₁ y₂ a ↦ ?_, fun x₁ x₂ y b ↦ ?_⟩ <;>
    (cases fa0 <;> cases fa1 <;> cases fb0 <;> cases fb1 <;>
      first | (cases x <;> cases y₁ <;> cases y₂ <;> cases a <;> simp)
            | (cases x₁ <;> cases x₂ <;> cases y <;> cases b <;> simp))

/-- Every deterministic local bipartite strategy satisfies `bipQuadFunctional ≤ 1` (in fact
equality $= 1$). -/
theorem bipQuadFunctional_detBipartiteCorr_le_one (fa0 fa1 fb0 fb1 : Bool) :
    bipQuadFunctional (detBipartiteCorr fa0 fa1 fb0 fb1) ≤ 1 := by
  rw [bipQuadFunctional_def]
  simp only [Fintype.sum_bool, bipPB_apply, bipS_apply, bipD_apply, bipM_apply,
    detBipartiteCorr_apply, quadTerm_def]
  cases fa0 <;> cases fa1 <;> cases fb0 <;> cases fb1 <;> norm_num

/-- Every classical local bipartite correlation `IsLocalBipartiteCorr q` satisfies
`IsNoSignaling2 q`. -/
theorem isNoSignaling2_of_isLocalBipartiteCorr {q : BinaryBipartiteCorr}
    (hloc : IsLocalBipartiteCorr q) : IsNoSignaling2 q := by
  rcases hloc with ⟨w, _, _, hq⟩
  refine ⟨fun x y₁ y₂ a ↦ ?_, fun x₁ x₂ y b ↦ ?_⟩ <;>
    (simp_rw [hq]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun s _ ↦ ?_; simp_rw [← Finset.mul_sum])
  · rw [(isNoSignaling2_detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2).1 x y₁ y₂ a]
  · rw [(isNoSignaling2_detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2).2 x₁ x₂ y b]

/-- Every classical local bipartite correlation `IsLocalBipartiteCorr q` satisfies
`bipQuadFunctional q ≤ 1`. -/
theorem bipQuadFunctional_le_one_of_isLocalBipartiteCorr {q : BinaryBipartiteCorr}
    (hloc : IsLocalBipartiteCorr q) : bipQuadFunctional q ≤ 1 := by
  rcases hloc with ⟨w, hw0, hw1, hq⟩
  rw [show q = fun x y a b ↦ ∑ s : (Bool × Bool) × (Bool × Bool),
      w s * detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2 x y a b from by ext x y a b; exact hq x y a b]
  calc bipQuadFunctional _
      ≤ ∑ s : (Bool × Bool) × (Bool × Bool),
          w s * bipQuadFunctional (detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2) :=
        bipQuadFunctional_finset_convex Finset.univ w _ (fun s _ ↦ hw0 s)
          (fun s _ ↦ isBipartiteCorr_detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2)
          (fun s _ ↦ isNoSignaling2_detBipartiteCorr s.1.1 s.1.2 s.2.1 s.2.2)
    _ ≤ ∑ s : (Bool × Bool) × (Bool × Bool), w s * 1 := Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (bipQuadFunctional_detBipartiteCorr_le_one _ _ _ _) (hw0 s)
    _ = 1 := by simp [hw1]

/-- Every classical local bipartite correlation satisfies `BipartiteProtocolIC` (both Eq. (6) and
repaired Eq. (7) across every $\varepsilon \in [0, 1]$). -/
theorem bipartiteProtocolIC_of_isLocalBipartiteCorr {q : BinaryBipartiteCorr}
    (hloc : IsLocalBipartiteCorr q)
    (hq : IsBipartiteCorr q := isBipartiteCorr_of_isLocalBipartiteCorr hloc) :
    BipartiteProtocolIC q hq :=
  bipartiteProtocolIC_of_bipQuadFunctional_le_one hq (isNoSignaling2_of_isLocalBipartiteCorr hloc)
    (bipQuadFunctional_le_one_of_isLocalBipartiteCorr hloc)

end TsirelsonThreshold

end Papers.arxiv_2405_20115

end

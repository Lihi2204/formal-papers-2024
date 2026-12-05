module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2411_03974.ConjunctionMGF
public import Papers.arxiv_2411_03974.Defs
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_03974.RandomMatrixRank

/-!
# Full-Rank Failure Bounds for Dependent Random Conjunction Matrices (`arXiv:2411.03974`)

This module proves unconditional finite-sample full-rank probability bounds (under standard Lean
axioms, without assuming entries are i.i.d.) for the actual dependent `m`-conjunction circuit
activation matrices arising in Algorithms 1–5 of `arXiv:2411.03974`:

* `controlCondPMF`, `rmcControlsPMF`, `ParallelControlLayer`, `parallelLayerPMF`, `prmcLayersPMF`,
  and `parallelActivationMatrix`: exact distributions of random control conditions in Algorithms 1
  (`RMC`) and 3 (`pRMC`).
* `prmc_marginal_eq_rmc`: for each fixed block `j : Fin p`, the marginal of a uniform
  `ParallelControlLayer s p m` is the exact uniform `controlCondPMF`.
* `rmc_rank_fail_prob_iid_le`: Hoeffding U-statistic convexity bound
  `\Pr[\mathrm{rank}(X) < t] \le \sum_{w=1}^t \binom{t}{w} M_1(m, w, M/R')^{R'}` for `R' m \le s`.
* `prmc_rank_fail_prob_iid_le`: parallel Jensen bound
  `\Pr[\mathrm{rank}(X_{\mathrm{par}}) < t] \le \sum_{w=1}^t \binom{t}{w} M_1(m, w, L)^p`.
-/

public section

namespace Papers.arxiv_2411_03974

open scoped BigOperators NNReal ENNReal
open Filter Cslib.Probability Matrix

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem rank_eq_row_card_iff_vecMul_eq_zero_general {ι : Type*} [Fintype ι]
    {l : ℕ} (M : Matrix (Fin l) ι (ZMod 2)) :
    M.rank = l ↔ ∀ c : Fin l → ZMod 2, c ᵥ* M = 0 → c = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htrans : M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
  have hdom : Module.finrank (ZMod 2) (Fin l → ZMod 2) = l := Module.finrank_fin_fun (ZMod 2)
  rw [hdom] at hrn
  have hrank_def : Mᵀ.rank = Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin Mᵀ)) := rfl
  rw [htrans, hrank_def]
  constructor
  · intro hr c hc
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin Mᵀ)) = 0 := by omega
    have hker_bot : LinearMap.ker (Matrix.mulVecLin Mᵀ) = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    have hmem : c ∈ LinearMap.ker (Matrix.mulVecLin Mᵀ) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, hc]
    rw [hker_bot, Submodule.mem_bot] at hmem
    exact hmem
  · intro hinj
    have hker_bot : LinearMap.ker (Matrix.mulVecLin Mᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hc
      exact hinj c hc
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin Mᵀ)) = 0 := by
      rw [hker_bot, finrank_bot]
    omega

/-! ### Control-Condition and Parallel-Layer Distributions -/

/-- Equivalence between `ControlCond s m` and pairs `(wires, pat)`. -/
def controlCondEquiv (s m : ℕ) : ControlCond s m ≃ (Fin m ↪ Fin s) × (Fin m → Bool) where
  toFun c := (c.wires, c.pat)
  invFun p := ⟨p.1, p.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by cases p; rfl

/-- `Fintype` instance on `ControlCond s m` induced by `controlCondEquiv`. -/
noncomputable instance instFintypeControlCond (s m : ℕ) : Fintype (ControlCond s m) :=
  Fintype.ofEquiv _ (controlCondEquiv s m).symm

/-- `ControlCond s m` is nonempty whenever `m ≤ s`. -/
theorem nonemptyControlCond {s m : ℕ} (hm : m ≤ s) : Nonempty (ControlCond s m) :=
  ⟨⟨Fin.castLEEmb hm, fun _ => false⟩⟩

/-- Uniform distribution on `m`-qubit control conditions on `s` qubits (`RMC`, Algorithm 1). -/
noncomputable def controlCondPMF {s m : ℕ} (hm : m ≤ s) : PMF (ControlCond s m) :=
  @PMF.uniformOfFintype (ControlCond s m) _ (nonemptyControlCond hm)

theorem controlCondPMF_apply {s m : ℕ} (hm : m ≤ s) (c : ControlCond s m) :
    controlCondPMF hm c = (Fintype.card (ControlCond s m) : ℝ≥0∞)⁻¹ := by
  exact @PMF.uniformOfFintype_apply (ControlCond s m) _ (nonemptyControlCond hm) c

/-- Distribution of `M` i.i.d. uniform control conditions (`M` calls to `RMC`). -/
noncomputable def rmcControlsPMF {s m : ℕ} (hm : m ≤ s) (M : ℕ) : PMF (Fin M → ControlCond s m) :=
  Cslib.Probability.PMF.pi fun _ : Fin M => controlCondPMF hm

theorem rmcControlsPMF_apply {s m : ℕ} (hm : m ≤ s) (M : ℕ) (cs : Fin M → ControlCond s m) :
    rmcControlsPMF hm M cs = ∏ q : Fin M, controlCondPMF hm (cs q) := by
  simp [rmcControlsPMF, Cslib.Probability.PMF.pi_apply]

/-- A single parallel layer of `p` disjoint `m`-qubit control conditions on `s` qubits (`pRMC`,
Algorithm 3). -/
@[ext] structure ParallelControlLayer (s p m : ℕ) where
  /-- Embedding of `p` disjoint `m`-tuples of control wires into `Fin s`. -/
  wires : Fin p × Fin m ↪ Fin s
  /-- Independent Boolean control patterns for each of the `p` blocks. -/
  pat : Fin p → Fin m → Bool

/-- Extract the `j`-th control condition from a parallel control layer. -/
def ParallelControlLayer.cond {s p m : ℕ} (L : ParallelControlLayer s p m) (j : Fin p) :
    ControlCond s m where
  wires := ⟨fun k => L.wires (j, k), fun _ _ h => (Prod.mk.inj (L.wires.injective h)).2⟩
  pat := L.pat j

@[simp] theorem ParallelControlLayer.cond_wires {s p m : ℕ} (L : ParallelControlLayer s p m)
    (j : Fin p) (k : Fin m) : (L.cond j).wires k = L.wires (j, k) := by rfl

@[simp] theorem ParallelControlLayer.cond_pat {s p m : ℕ} (L : ParallelControlLayer s p m)
    (j : Fin p) (k : Fin m) : (L.cond j).pat k = L.pat j k := by rfl

/-- Equivalence between `ParallelControlLayer s p m` and `(wires, pat)`. -/
def parallelControlLayerEquiv (s p m : ℕ) :
    ParallelControlLayer s p m ≃ (Fin p × Fin m ↪ Fin s) × (Fin p → Fin m → Bool) where
  toFun L := (L.wires, L.pat)
  invFun q := ⟨q.1, q.2⟩
  left_inv L := by cases L; rfl
  right_inv q := by cases q; rfl

/-- `Fintype` instance on `ParallelControlLayer s p m`. -/
noncomputable instance instFintypeParallelControlLayer (s p m : ℕ) :
    Fintype (ParallelControlLayer s p m) :=
  Fintype.ofEquiv _ (parallelControlLayerEquiv s p m).symm

/-- `ParallelControlLayer s p m` is nonempty whenever `p * m ≤ s`. -/
theorem nonemptyParallelControlLayer {s p m : ℕ} (hpm : p * m ≤ s) :
    Nonempty (ParallelControlLayer s p m) :=
  ⟨⟨finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hpm), fun _ _ => false⟩⟩

/-- Uniform distribution on a single parallel control layer (`pRMC`). -/
noncomputable def parallelLayerPMF {s p m : ℕ} (hpm : p * m ≤ s) :
    PMF (ParallelControlLayer s p m) :=
  @PMF.uniformOfFintype (ParallelControlLayer s p m) _ (nonemptyParallelControlLayer hpm)

/-- Distribution of `L` i.i.d. uniform parallel control layers (`L` calls to `pRMC`). -/
noncomputable def prmcLayersPMF {s p m : ℕ} (hpm : p * m ≤ s) (L : ℕ) :
    PMF (Fin L → ParallelControlLayer s p m) :=
  Cslib.Probability.PMF.pi fun _ : Fin L => parallelLayerPMF hpm

theorem prmcLayersPMF_apply {s p m : ℕ} (hpm : p * m ≤ s) (L : ℕ)
    (Ls : Fin L → ParallelControlLayer s p m) :
    prmcLayersPMF hpm L Ls = ∏ r : Fin L, parallelLayerPMF hpm (Ls r) := by
  simp [prmcLayersPMF, Cslib.Probability.PMF.pi_apply]

/-- The `t × (L * p)` binary activation matrix of `L` parallel control layers acting on `t`
basis strings `xs : Fin t → Fin s → Bool`. -/
def parallelActivationMatrix {s p m t L : ℕ} (xs : Fin t → Fin s → Bool)
    (Ls : Fin L → ParallelControlLayer s p m) :
    Matrix (Fin t) (Fin L × Fin p) (ZMod 2) :=
  Matrix.of fun r q => if ((Ls q.1).cond q.2).matches (xs r) then 1 else 0

@[simp] theorem parallelActivationMatrix_apply {s p m t L : ℕ} (xs : Fin t → Fin s → Bool)
    (Ls : Fin L → ParallelControlLayer s p m) (r : Fin t) (q : Fin L × Fin p) :
    parallelActivationMatrix xs Ls r q = if ((Ls q.1).cond q.2).matches (xs r) then 1 else 0 := by
  rfl

/-- Average rank-deficiency probability of `RMC` over `t` i.i.d. uniform strings in `{0,1}^s`. -/
noncomputable def rmcRankFailProbIID (s m t M : ℕ) (hm : m ≤ s) : ℝ :=
  ∑ xs : Fin t → Fin s → Bool,
    (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
      ∑ cs : Fin M → ControlCond s m,
        if (activationMatrix xs cs).rank ≠ t then (rmcControlsPMF hm M cs).toReal else 0

/-- Average rank-deficiency probability of `RMC` over `t` distinct random strings in `{0,1}^s`. -/
noncomputable def rmcRankFailProbDistinct (s m t M : ℕ) (hm : m ≤ s) : ℝ :=
  ((Fintype.card (Fin t ↪ (Fin s → Bool)) : ℝ))⁻¹ *
    ∑ xs : Fin t ↪ (Fin s → Bool),
      ∑ cs : Fin M → ControlCond s m,
        if (activationMatrix xs cs).rank ≠ t then (rmcControlsPMF hm M cs).toReal else 0

/-- Average rank-deficiency probability of `L` parallel `pRMC` layers over `t` i.i.d. uniform
strings in `{0,1}^s`. -/
noncomputable def prmcRankFailProbIID (s p m t L : ℕ) (hpm : p * m ≤ s) : ℝ :=
  ∑ xs : Fin t → Fin s → Bool,
    (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
      ∑ Ls : Fin L → ParallelControlLayer s p m,
        if (parallelActivationMatrix xs Ls).rank ≠ t then (prmcLayersPMF hpm L Ls).toReal else 0

/-- Average rank-deficiency probability of `L` parallel `pRMC` layers over `t` distinct random
strings in `{0,1}^s`. -/
noncomputable def prmcRankFailProbDistinct (s p m t L : ℕ) (hpm : p * m ≤ s) : ℝ :=
  ((Fintype.card (Fin t ↪ (Fin s → Bool)) : ℝ))⁻¹ *
    ∑ xs : Fin t ↪ (Fin s → Bool),
      ∑ Ls : Fin L → ParallelControlLayer s p m,
        if (parallelActivationMatrix xs Ls).rank ≠ t then (prmcLayersPMF hpm L Ls).toReal else 0

theorem rmcRankFailProbIID_eq_sum (s m t M : ℕ) (hm : m ≤ s) :
    rmcRankFailProbIID s m t M hm = ∑ xs : Fin t → Fin s → Bool,
      (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal * ∑ cs : Fin M → ControlCond s m,
        if (activationMatrix xs cs).rank ≠ t then (rmcControlsPMF hm M cs).toReal else 0 := by rfl

theorem rmcRankFailProbDistinct_eq_sum (s m t M : ℕ) (hm : m ≤ s) :
    rmcRankFailProbDistinct s m t M hm = ((Fintype.card (Fin t ↪ (Fin s → Bool)) : ℝ))⁻¹ *
      ∑ xs : Fin t ↪ (Fin s → Bool), ∑ cs : Fin M → ControlCond s m,
        if (activationMatrix xs cs).rank ≠ t then (rmcControlsPMF hm M cs).toReal else 0 := by rfl

theorem prmcRankFailProbIID_eq_sum (s p m t L : ℕ) (hpm : p * m ≤ s) :
    prmcRankFailProbIID s p m t L hpm = ∑ xs : Fin t → Fin s → Bool,
      (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
        ∑ Ls : Fin L → ParallelControlLayer s p m,
          if (parallelActivationMatrix xs Ls).rank ≠ t then
            (prmcLayersPMF hpm L Ls).toReal else 0 := by rfl

theorem prmcRankFailProbDistinct_eq_sum (s p m t L : ℕ) (hpm : p * m ≤ s) :
    prmcRankFailProbDistinct s p m t L hpm = ((Fintype.card (Fin t ↪ (Fin s → Bool)) : ℝ))⁻¹ *
      ∑ xs : Fin t ↪ (Fin s → Bool), ∑ Ls : Fin L → ParallelControlLayer s p m,
        if (parallelActivationMatrix xs Ls).rank ≠ t then
          (prmcLayersPMF hpm L Ls).toReal else 0 := by rfl

/-! ### Expectation Conditioning on Distinctness and Embedding Symmetry -/

/-- For any nonnegative function `g` on `t`-tuples, conditioning uniform i.i.d. draws on
injectivity multiplies the expectation by at most `2` whenever `2 * t^2 ≤ |α|`. -/
theorem expect_injective_le_two_mul_iid {α : Type*} [Fintype α] [Nonempty α]
    {t : ℕ} (ht : 2 * t ^ 2 ≤ Fintype.card α) (g : (Fin t → α) → ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    ((Fintype.card (Fin t ↪ α) : ℝ))⁻¹ * ∑ x : Fin t ↪ α, g x ≤
      2 * ∑ x : Fin t → α, (PMF.uniformOfFintype (Fin t → α) x).toReal * g x := by
  classical
  let N := Fintype.card α
  have hNpos : 0 < N := Fintype.card_pos
  have htN : t ≤ N := by nlinarith
  have hcard_emb : Fintype.card (Fin t ↪ α) = Nat.descFactorial N t := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
  have hcard_fun : Fintype.card (Fin t → α) = N ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hratio_ge : (1 / 2 : ℝ) ≤ (Nat.descFactorial N t : ℝ) / (N : ℝ) ^ t := by
    have hprod : (Nat.descFactorial N t : ℝ) / (N : ℝ) ^ t =
        ∏ r ∈ Finset.range t, (1 - (r : ℝ) / (N : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hpow : (N : ℝ) ^ t = ∏ _r ∈ Finset.range t, (N : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrN : r ≤ N := (Finset.mem_range.mp hr).le.trans htN
      rw [Nat.cast_sub hrN]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      field_simp [hNne]
    rw [hprod]
    have h1sub : ∀ k ≤ t, 1 - ∏ r ∈ Finset.range k, (1 - (r : ℝ) / (N : ℝ)) ≤
        ∑ r ∈ Finset.range k, (r : ℝ) / (N : ℝ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        have hih := ih (Nat.le_of_succ_le hk)
        have hle1 : ∏ r ∈ Finset.range k, (1 - (r : ℝ) / (N : ℝ)) ≤ 1 :=
          Finset.prod_le_one₀
            (fun r hr => by
              have hle : (r : ℝ) / (N : ℝ) ≤ 1 :=
                (div_le_one (by exact_mod_cast hNpos)).mpr
                  (by exact_mod_cast (Finset.mem_range.mp hr).le.trans (by omega : k ≤ N))
              linarith)
            (fun r _ => by linarith [show (0 : ℝ) ≤ (r : ℝ) / (N : ℝ) by positivity])
        have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
        nlinarith
    have hsum_le : ∑ r ∈ Finset.range t, (r : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [← Finset.sum_div, div_le_iff₀ (by exact_mod_cast hNpos : (0 : ℝ) < (N : ℝ))]
      have hs : ∑ r ∈ Finset.range t, (r : ℝ) ≤ (t : ℝ) ^ 2 := by
        calc
          ∑ r ∈ Finset.range t, (r : ℝ) ≤ ∑ _r ∈ Finset.range t, (t : ℝ) :=
            Finset.sum_le_sum fun r hr => by exact_mod_cast (Finset.mem_range.mp hr).le
          _ = (t : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
      have h2t : 2 * (t : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast ht
      linarith
    linarith [h1sub t le_rfl]
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial N t : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr htN
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ t := by positivity
  have hsum_le : ∑ x : Fin t ↪ α, g x ≤ ∑ x : Fin t → α, g x := by
    let embImg : Finset (Fin t → α) := Finset.univ.image (fun x : Fin t ↪ α => (x : Fin t → α))
    have h1 : ∑ x : Fin t ↪ α, g x = ∑ y ∈ embImg, g y := by
      rw [Finset.sum_image (fun x₁ _ x₂ _ hEq => DFunLike.coe_injective hEq)]
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg hg
  have hrhs : ∑ x : Fin t → α, (PMF.uniformOfFintype (Fin t → α) x).toReal * g x =
      ((N : ℝ) ^ t)⁻¹ * ∑ x : Fin t → α, g x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_fun,
      Nat.cast_pow]
  rw [hrhs, hcard_emb]
  have hden : ((Nat.descFactorial N t : ℝ))⁻¹ ≤ 2 * ((N : ℝ) ^ t)⁻¹ := by
    rw [le_div_iff₀ hpow_pos] at hratio_ge
    rw [inv_le_iff_one_le_mul₀' hdesc_pos]
    have hmul : (Nat.descFactorial N t : ℝ) * (2 * ((N : ℝ) ^ t)⁻¹) =
        (2 * (Nat.descFactorial N t : ℝ)) / (N : ℝ) ^ t := by ring
    rw [hmul, one_le_div hpow_pos]
    linarith
  have hsum_nn : 0 ≤ ∑ x : Fin t ↪ α, g x := Finset.sum_nonneg fun x _ => hg x
  calc
    ((Nat.descFactorial N t : ℝ))⁻¹ * ∑ x : Fin t ↪ α, g x
      ≤ (2 * ((N : ℝ) ^ t)⁻¹) * ∑ x : Fin t ↪ α, g x :=
        mul_le_mul_of_nonneg_right hden hsum_nn
    _ ≤ (2 * ((N : ℝ) ^ t)⁻¹) * ∑ x : Fin t → α, g x :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * (((N : ℝ) ^ t)⁻¹ * ∑ x : Fin t → α, g x) := by ring

theorem rmcRankFailProbDistinct_le_two_mul_iid {s m t M : ℕ} (hm : m ≤ s)
    (ht : 2 * t ^ 2 ≤ 2 ^ s) :
    rmcRankFailProbDistinct s m t M hm ≤ 2 * rmcRankFailProbIID s m t M hm := by
  have hcard : Fintype.card (Fin s → Bool) = 2 ^ s := by
    simp [Fintype.card_bool, Fintype.card_fin]
  exact expect_injective_le_two_mul_iid (by rwa [hcard])
    (fun xs => ∑ cs : Fin M → ControlCond s m,
      if (activationMatrix xs cs).rank ≠ t then (rmcControlsPMF hm M cs).toReal else 0)
    (fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl])

theorem prmcRankFailProbDistinct_le_two_mul_iid {s p m t L : ℕ} (hpm : p * m ≤ s)
    (ht : 2 * t ^ 2 ≤ 2 ^ s) :
    prmcRankFailProbDistinct s p m t L hpm ≤ 2 * prmcRankFailProbIID s p m t L hpm := by
  have hcard : Fintype.card (Fin s → Bool) = 2 ^ s := by
    simp [Fintype.card_bool, Fintype.card_fin]
  exact expect_injective_le_two_mul_iid (by rwa [hcard])
    (fun xs => ∑ Ls : Fin L → ParallelControlLayer s p m,
      if (parallelActivationMatrix xs Ls).rank ≠ t then (prmcLayersPMF hpm L Ls).toReal else 0)
    (fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl])

/-- Given any two embeddings `e₁, e₂ : Fin m ↪ Fin s`, there exists a permutation `σ` of `Fin s`
transporting `e₁` to `e₂`. -/
private theorem exists_perm_comp_embedding {s m : ℕ} (e₁ e₂ : Fin m ↪ Fin s) :
    ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin m, σ (e₁ k) = e₂ k := by
  classical
  let A₁ : Finset (Fin s) := Finset.univ.image e₁
  let A₂ : Finset (Fin s) := Finset.univ.image e₂
  have hA₁ : A₁.card = m := by
    rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
  have hA₂ : A₂.card = m := by
    rw [Finset.card_image_of_injective _ e₂.injective, Finset.card_univ, Fintype.card_fin]
  have hcomp_card : Fintype.card {x : Fin s // x ∉ A₁} = Fintype.card {x : Fin s // x ∉ A₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    have h1 : Fintype.card {x : Fin s // x ∈ A₁} = m := by rw [Fintype.card_coe, hA₁]
    have h2 : Fintype.card {x : Fin s // x ∈ A₂} = m := by rw [Fintype.card_coe, hA₂]
    rw [h1, h2]
  let eComp : {x : Fin s // x ∉ A₁} ≃ {x : Fin s // x ∉ A₂} := Fintype.equivOfCardEq hcomp_card
  let toFin₁ : {x : Fin s // x ∈ A₁} ≃ Fin m :=
    { toFun := fun ⟨x, hx⟩ => Classical.choose (Finset.mem_image.mp hx)
      invFun := fun k => ⟨e₁ k, Finset.mem_image_of_mem e₁ (Finset.mem_univ k)⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp hx)).2
      right_inv := fun k => e₁.injective
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem e₁ (Finset.mem_univ k)))).2 }
  let fromFin₂ : Fin m ≃ {x : Fin s // x ∈ A₂} :=
    { toFun := fun k => ⟨e₂ k, Finset.mem_image_of_mem e₂ (Finset.mem_univ k)⟩
      invFun := fun ⟨x, hx⟩ => Classical.choose (Finset.mem_image.mp hx)
      left_inv := fun k => e₂.injective
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem e₂ (Finset.mem_univ k)))).2
      right_inv := fun ⟨x, hx⟩ => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp hx)).2 }
  let eImg : {x : Fin s // x ∈ A₁} ≃ {x : Fin s // x ∈ A₂} := toFin₁.trans fromFin₂
  let σ : Equiv.Perm (Fin s) :=
    (Equiv.sumCompl (· ∈ A₁)).symm.trans ((Equiv.sumCongr eImg eComp).trans
      (Equiv.sumCompl (· ∈ A₂)))
  refine ⟨σ, fun k => ?_⟩
  have hmem : e₁ k ∈ A₁ := Finset.mem_image_of_mem e₁ (Finset.mem_univ k)
  have hleft : (Equiv.sumCompl (· ∈ A₁)).symm (e₁ k) = Sum.inl ⟨e₁ k, hmem⟩ := by
    apply (Equiv.sumCompl (· ∈ A₁)).injective
    simp
  have hto : toFin₁ ⟨e₁ k, hmem⟩ = k := toFin₁.right_inv k
  simp [σ, hleft, eImg, hto, fromFin₂]

/-- Projection of a block embedding `π : Fin R × Fin m ↪ Fin s` to its `j`-th block. -/
private def blockProj {s R m : ℕ} (j : Fin R) (π : Fin R × Fin m ↪ Fin s) : Fin m ↪ Fin s :=
  ⟨fun k => π (j, k), fun _ _ h => (Prod.mk.inj (π.injective h)).2⟩

/-- Every single-block embedding `e : Fin m ↪ Fin s` has the exact same number of extensions to a
disjoint `R`-block embedding `π : Fin R × Fin m ↪ Fin s` with `blockProj j π = e`. -/
private theorem blockProj_fiber_card_const {s R m : ℕ} (j : Fin R) (e₁ e₂ : Fin m ↪ Fin s) :
    (Finset.univ.filter fun π : Fin R × Fin m ↪ Fin s => blockProj j π = e₁).card =
      (Finset.univ.filter fun π : Fin R × Fin m ↪ Fin s => blockProj j π = e₂).card := by
  classical
  rcases exists_perm_comp_embedding e₁ e₂ with ⟨σ, hσ⟩
  refine Finset.card_bij (fun π _ => π.trans σ.toEmbedding) ?_ ?_ ?_
  · intro π hπ
    have hproj : blockProj j π = e₁ := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, DFunLike.ext _ _ fun k => ?_⟩
    change σ (π (j, k)) = e₂ k
    have hk : π (j, k) = e₁ k := congrFun (congrArg DFunLike.coe hproj) k
    rw [hk, hσ k]
  · intro π₁ _ π₂ _ hEq
    exact DFunLike.ext _ _ fun p => σ.injective (congrFun (congrArg DFunLike.coe hEq) p)
  · intro π hπ
    have hproj : blockProj j π = e₂ := (Finset.mem_filter.mp hπ).2
    refine ⟨π.trans σ.symm.toEmbedding,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, DFunLike.ext _ _ fun k => ?_⟩,
      DFunLike.ext _ _ fun p => by simp⟩
    change σ.symm (π (j, k)) = e₁ k
    have hk : π (j, k) = e₂ k := congrFun (congrArg DFunLike.coe hproj) k
    rw [hk, ← hσ k, σ.symm_apply_apply]

/-- Symmetry identity: for fixed block index `j`, the uniform average of `f (blockProj j π)` over
all `R`-block embeddings equals the uniform average of `f e` over all `m`-embeddings. -/
private theorem avg_blockProj_eq_avg_embedding {s R m : ℕ} (hRm : R * m ≤ s) (j : Fin R)
    (f : (Fin m ↪ Fin s) → ℝ) :
    ((Fintype.card (Fin R × Fin m ↪ Fin s) : ℝ))⁻¹ *
        ∑ π : Fin R × Fin m ↪ Fin s, f (blockProj j π) =
      ((Fintype.card (Fin m ↪ Fin s) : ℝ))⁻¹ * ∑ e : Fin m ↪ Fin s, f e := by
  classical
  have hm : m ≤ s := by
    have hRpos : 1 ≤ R := Fin.pos j
    exact (Nat.le_mul_of_pos_left m hRpos).trans hRm
  let e₀ : Fin m ↪ Fin s := Fin.castLEEmb hm
  let c : ℕ := (Finset.univ.filter fun π : Fin R × Fin m ↪ Fin s => blockProj j π = e₀).card
  have hfib : ∀ e : Fin m ↪ Fin s,
      (Finset.univ.filter fun π : Fin R × Fin m ↪ Fin s => blockProj j π = e).card = c :=
    fun e => blockProj_fiber_card_const j e e₀
  have hsum : ∑ π : Fin R × Fin m ↪ Fin s, f (blockProj j π) =
      (c : ℝ) * ∑ e : Fin m ↪ Fin s, f e := by
    rw [Finset.mul_sum]
    have hfiber_sum := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin m ↪ Fin s))) (g := blockProj j)
      (fun _ _ => Finset.mem_univ _) (fun π => f (blockProj j π))
    rw [← hfiber_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hcongr : ∑ π ∈ Finset.univ.filter (fun π => blockProj j π = e), f (blockProj j π) =
        ∑ _π ∈ Finset.univ.filter (fun π => blockProj j π = e), f e :=
      Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    rw [hcongr, Finset.sum_const, hfib e, nsmul_eq_mul]
  have hcard_tot : Fintype.card (Fin R × Fin m ↪ Fin s) = c * Fintype.card (Fin m ↪ Fin s) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin m ↪ Fin s))) (g := blockProj j)
      (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hfib] at h1
    rw [← h1, mul_comm]
  have hne_emb : Nonempty (Fin R × Fin m ↪ Fin s) :=
    ⟨finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hRm)⟩
  have hcard_pos : 0 < Fintype.card (Fin R × Fin m ↪ Fin s) := Fintype.card_pos
  have hc_ne : (c : ℝ) ≠ 0 := by
    intro hc0
    have hc_nat : c = 0 := Nat.cast_eq_zero.mp hc0
    rw [hc_nat, zero_mul] at hcard_tot
    omega
  rw [hsum, hcard_tot, Nat.cast_mul, mul_inv]
  field_simp [hc_ne]

/-- **Marginal equivalence of `pRMC` and `RMC`**: for any fixed parallel slot `j : Fin p`, the
marginal distribution of `L.cond j` under `parallelLayerPMF hpm` is identically `controlCondPMF`. -/
theorem prmc_marginal_eq_rmc {s p m : ℕ} (hpm : p * m ≤ s) (j : Fin p) :
    (parallelLayerPMF hpm).map (fun L => L.cond j) =
      controlCondPMF ((Nat.le_mul_of_pos_left m (Fin.pos j)).trans hpm) := by
  classical
  have hm : m ≤ s := (Nat.le_mul_of_pos_left m (Fin.pos j)).trans hpm
  have hneP : Nonempty (ParallelControlLayer s p m) := nonemptyParallelControlLayer hpm
  have hneC : Nonempty (ControlCond s m) := nonemptyControlCond hm
  ext c
  rw [PMF.map_apply, tsum_fintype, controlCondPMF, PMF.uniformOfFintype_apply]
  have hfiber : (Finset.univ.filter fun L : ParallelControlLayer s p m => L.cond j = c).card =
      (Finset.univ.filter fun π : Fin p × Fin m ↪ Fin s => blockProj j π = c.wires).card *
        (Fintype.card (Fin m → Bool)) ^ (p - 1) := by
    let eLayer := parallelControlLayerEquiv s p m
    have hbij : (Finset.univ.filter fun L : ParallelControlLayer s p m => L.cond j = c).card =
        (Finset.univ.filter fun q : (Fin p × Fin m ↪ Fin s) × (Fin p → Fin m → Bool) =>
          blockProj j q.1 = c.wires ∧ q.2 j = c.pat).card := by
      refine Finset.card_bij (fun L _ => eLayer L) ?_ ?_ ?_
      · intro L hL
        have hEq : L.cond j = c := (Finset.mem_filter.mp hL).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact congrArg ControlCond.wires hEq
        · exact congrArg ControlCond.pat hEq
      · intro L₁ _ L₂ _ hEq; exact eLayer.injective hEq
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hw, hp⟩
        refine ⟨eLayer.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          eLayer.apply_symm_apply q⟩
        exact ControlCond.ext hw hp
    rw [hbij]
    have hprod : (Finset.univ.filter fun q : (Fin p × Fin m ↪ Fin s) × (Fin p → Fin m → Bool) =>
          blockProj j q.1 = c.wires ∧ q.2 j = c.pat) =
        (Finset.univ.filter fun π : Fin p × Fin m ↪ Fin s => blockProj j π = c.wires) ×ˢ
        (Finset.univ.filter fun pat : Fin p → Fin m → Bool => pat j = c.pat) := by
      ext ⟨π, pat⟩; simp
    rw [hprod, Finset.card_product]
    congr 1
    let restEquiv : {pat : Fin p → Fin m → Bool // pat j = c.pat} ≃
        ({i : Fin p // i ≠ j} → Fin m → Bool) :=
      { toFun := fun pat i => pat.1 i.1
        invFun := fun f =>
          ⟨fun i => if h : i = j then c.pat else f ⟨i, h⟩, by simp⟩
        left_inv := fun ⟨pat, hpat⟩ => Subtype.ext (funext fun i => by
          by_cases h : i = j
          · subst h; simp [hpat]
          · simp [h])
        right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
    rw [← Fintype.card_coe,
      Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => by simp).trans restEquiv),
      Fintype.card_fun]
    have hcard_ne : Fintype.card {i : Fin p // i ≠ j} = p - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {i : Fin p // i = j} = 1 := Fintype.card_unique
      rw [h1]
    rw [hcard_ne]
  have hfib_const : ∀ e : Fin m ↪ Fin s,
      (Finset.univ.filter fun π : Fin p × Fin m ↪ Fin s => blockProj j π = e).card =
        (Finset.univ.filter fun π : Fin p × Fin m ↪ Fin s => blockProj j π = c.wires).card :=
    fun e => blockProj_fiber_card_const j e c.wires
  have hcard_emb : Fintype.card (Fin p × Fin m ↪ Fin s) =
      (Finset.univ.filter fun π : Fin p × Fin m ↪ Fin s => blockProj j π = c.wires).card *
        Fintype.card (Fin m ↪ Fin s) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin m ↪ Fin s))) (g := blockProj j)
      (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hfib_const] at h1
    rw [← h1, mul_comm]
  have hcard_L : Fintype.card (ParallelControlLayer s p m) =
      (Finset.univ.filter fun L : ParallelControlLayer s p m => L.cond j = c).card *
        Fintype.card (ControlCond s m) := by
    rw [hfiber, Fintype.card_congr (parallelControlLayerEquiv s p m),
      Fintype.card_congr (controlCondEquiv s m), Fintype.card_prod, Fintype.card_prod,
      hcard_emb, Fintype.card_fun, Fintype.card_fin]
    have hp1 : 1 ≤ p := Fin.pos j
    have hpow : Fintype.card (Fin m → Bool) ^ p =
        Fintype.card (Fin m → Bool) ^ (p - 1) * Fintype.card (Fin m → Bool) := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    rw [hpow]; ring
  have hsum : (∑ L : ParallelControlLayer s p m,
      if c = L.cond j then parallelLayerPMF hpm L else 0) =
      ((Finset.univ.filter fun L : ParallelControlLayer s p m => L.cond j = c).card : ℝ≥0∞) *
        (Fintype.card (ParallelControlLayer s p m) : ℝ≥0∞)⁻¹ := by
    have hrew : ∀ L : ParallelControlLayer s p m,
        (if c = L.cond j then parallelLayerPMF hpm L else 0) =
          if L.cond j = c then (Fintype.card (ParallelControlLayer s p m) : ℝ≥0∞)⁻¹ else 0 := by
      intro L
      by_cases h : L.cond j = c
      · simp [h, parallelLayerPMF, PMF.uniformOfFintype_apply]
      · simp [h, Ne.symm h]
    simp_rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_congr rfl fun L _ => by
    by_cases h : c = L.cond j <;> simp [h]).trans (hsum.trans ?_)
  have hfib_pos : 0 <
      (Finset.univ.filter fun L : ParallelControlLayer s p m => L.cond j = c).card := by
    have htot_pos : 0 < Fintype.card (ParallelControlLayer s p m) := Fintype.card_pos
    by_contra h0
    have h0' :
        (Finset.univ.filter fun L : ParallelControlLayer s p m => L.cond j = c).card = 0 := by
      omega
    rw [h0', zero_mul] at hcard_L
    omega
  rw [hcard_L, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hfib_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hfib_pos.ne')
      (ENNReal.natCast_ne_top _), one_mul]

/-! ### Core Hoeffding U-Statistic and Parallel Jensen Rank Bounds -/

/-- Exact probability that a single uniform control condition `c : ControlCond s m` gives zero
parity on row subset `S` for fixed strings `xs`: equals `1 - avg_e (oddBinCount / 2^m)`. -/
private theorem single_control_parity_zero_prob {s m t : ℕ} (hm : m ≤ s)
    (xs : Fin t → Fin s → Bool) (S : Finset (Fin t)) :
    (∑ c : ControlCond s m,
      if (∑ i ∈ S, if c.matches (xs i) then (1 : ZMod 2) else 0) = 0 then
        (controlCondPMF hm c).toReal
      else 0) =
      1 - ((Fintype.card (Fin m ↪ Fin s) : ℝ))⁻¹ *
        ∑ e : Fin m ↪ Fin s,
          (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
            xs ((S.equivFin.symm r).1) (e k)) : ℝ) / (2 : ℝ) ^ m := by
  classical
  have hcardB : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hneEmb : Nonempty (Fin m ↪ Fin s) := ⟨Fin.castLEEmb hm⟩
  have hEmb_pos : (0 : ℝ) < (Fintype.card (Fin m ↪ Fin s) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m ↪ Fin s)
  have hcardC : Fintype.card (ControlCond s m) = Fintype.card (Fin m ↪ Fin s) * 2 ^ m := by
    rw [Fintype.card_congr (controlCondEquiv s m), Fintype.card_prod, hcardB]
  have hneC : Nonempty (ControlCond s m) := nonemptyControlCond hm
  have hinner : ∀ e : Fin m ↪ Fin s,
      (Finset.univ.filter fun pat : Fin m → Bool =>
        (∑ i ∈ S, if (ControlCond.mk e pat).matches (xs i) then (1 : ZMod 2) else 0) = 0).card =
        2 ^ m - oddBinCount (fun r : Fin S.card => fun k : Fin m =>
          xs ((S.equivFin.symm r).1) (e k)) := by
    intro e
    let y : Fin S.card → Fin m → Bool := fun r k => xs ((S.equivFin.symm r).1) (e k)
    have hsum_eq : ∀ pat : Fin m → Bool,
        (∑ i ∈ S, if (ControlCond.mk e pat).matches (xs i) then (1 : ZMod 2) else 0) =
          ∑ r : Fin S.card, if y r = pat then (1 : ZMod 2) else 0 := by
      intro pat
      rw [← Finset.sum_attach S, ← Finset.univ_eq_attach]
      rw [← Fintype.sum_equiv S.equivFin.symm
        (fun r : Fin S.card => if y r = pat then (1 : ZMod 2) else 0)
        (fun i : S => if (ControlCond.mk e pat).matches (xs i.1) then (1 : ZMod 2) else 0)]
      intro r
      have hiff : (y r = pat) ↔
          ((ControlCond.mk e pat).matches (xs (S.equivFin.symm r).1) = true) := by
        rw [ControlCond.matches_eq_true_iff, funext_iff]
      by_cases h : y r = pat
      · simp [h, hiff.mp h]
      · have h' : (ControlCond.mk e pat).matches (xs (S.equivFin.symm r).1) = false :=
          Bool.eq_false_iff.mpr (mt hiff.mpr h)
        simp [h, h']
    let A := Finset.univ.filter fun pat : Fin m → Bool =>
      (∑ i ∈ S, if (ControlCond.mk e pat).matches (xs i) then (1 : ZMod 2) else 0) = 0
    let B := Finset.univ.filter fun pat : Fin m → Bool =>
      (∑ r : Fin S.card, if y r = pat then (1 : ZMod 2) else 0) ≠ 0
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro pat hA hB
      have h1 := (Finset.mem_filter.mp hA).2
      have h2 := (Finset.mem_filter.mp hB).2
      rw [hsum_eq pat] at h1
      exact h2 h1
    have hunion : A ∪ B = Finset.univ := by
      ext pat
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        hsum_eq pat, iff_true]
      exact em _
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hcardB] at hadd
    rw [oddBinCount_eq]
    change A.card = 2 ^ m - B.card
    omega
  rw [← Fintype.sum_equiv (controlCondEquiv s m).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hpmf : ∀ (e : Fin m ↪ Fin s) (pat : Fin m → Bool),
      (controlCondPMF hm ⟨e, pat⟩).toReal =
        ((Fintype.card (Fin m ↪ Fin s) : ℝ))⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by
    intro e pat
    rw [controlCondPMF, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcardC, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv]
  have hrew : ∀ e : Fin m ↪ Fin s,
      (∑ pat : Fin m → Bool,
        if (∑ i ∈ S, if (ControlCond.mk e pat).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
          (controlCondPMF hm ⟨e, pat⟩).toReal
        else 0) =
        ((Fintype.card (Fin m ↪ Fin s) : ℝ))⁻¹ *
          (1 - (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
            xs ((S.equivFin.symm r).1) (e k)) : ℝ) / (2 : ℝ) ^ m) := by
    intro e
    have hsum_ite : (∑ pat : Fin m → Bool,
        if (∑ i ∈ S, if (ControlCond.mk e pat).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
          (controlCondPMF hm ⟨e, pat⟩).toReal
        else 0) =
        ((Finset.univ.filter fun pat : Fin m → Bool =>
          (∑ i ∈ S, if (ControlCond.mk e pat).matches (xs i) then (1 : ZMod 2) else 0) = 0).card :
            ℝ) *
          (((Fintype.card (Fin m ↪ Fin s) : ℝ))⁻¹ * ((2 : ℝ) ^ m)⁻¹) := by
      simp_rw [hpmf e, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
    rw [hsum_ite, hinner e]
    have hle : oddBinCount (fun r : Fin S.card => fun k : Fin m =>
        xs ((S.equivFin.symm r).1) (e k)) ≤ 2 ^ m := oddBinCount_le _
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    field_simp [h2pos.ne']
  trans ∑ e : Fin m ↪ Fin s, ((Fintype.card (Fin m ↪ Fin s) : ℝ))⁻¹ *
      (1 - (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
        xs ((S.equivFin.symm r).1) (e k)) : ℝ) / (2 : ℝ) ^ m)
  · exact Finset.sum_congr rfl fun e _ => hrew e
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hEmb_pos.ne']

/-- Generic block-factoring lemma: for any fixed `R`-block embedding `π : Fin R × Fin m ↪ Fin s`,
row subset `S`, and block function `g : (Fin S.card → Fin m → Bool) → ℝ`, the expectation over
uniform `xs : Fin t → Fin s → Bool` of `∏ j, g (block j of xs|_S)` equals `(E_y[g y]) ^ R`. -/
theorem expect_prod_block_eq_pow {s R m t : ℕ} (π : Fin R × Fin m ↪ Fin s)
    (S : Finset (Fin t)) (g : (Fin S.card → Fin m → Bool) → ℝ) :
    (∑ xs : Fin t → Fin s → Bool,
      (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
        ∏ j : Fin R, g (fun r : Fin S.card => fun k : Fin m =>
          xs ((S.equivFin.symm r).1) (π (j, k)))) =
      (∑ y : Fin S.card → Fin m → Bool,
        (PMF.uniformOfFintype (Fin S.card → Fin m → Bool) y).toReal * g y) ^ R := by
  classical
  let ιS : Fin S.card ↪ Fin t :=
    ⟨fun r => (S.equivFin.symm r).1, fun r₁ r₂ h => S.equivFin.symm.injective (Subtype.ext h)⟩
  let Φ : (Fin R × Fin S.card × Fin m) ↪ (Fin t × Fin s) :=
    ⟨fun q => (ιS q.2.1, π (q.1, q.2.2)), by
      intro ⟨j₁, r₁, k₁⟩ ⟨j₂, r₂, k₂⟩ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hr : r₁ = r₂ := ιS.injective h1
      rcases Prod.mk.inj (π.injective h2) with ⟨hj, hk⟩
      subst hj; subst hr; subst hk; rfl⟩
  let eDom : (Fin t → Fin s → Bool) ≃ (Fin t × Fin s → Bool) := Equiv.curry _ _ _ |>.symm
  let eCod : (Fin R × Fin S.card × Fin m → Bool) ≃ (Fin R → Fin S.card → Fin m → Bool) :=
    { toFun := fun f j r k => f (j, r, k)
      invFun := fun h q => h q.1 q.2.1 q.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let proj : (Fin t → Fin s → Bool) → (Fin R → Fin S.card → Fin m → Bool) :=
    fun xs j r k => xs (ιS r) (π (j, k))
  have hproj_push : (PMF.uniformOfFintype (Fin t → Fin s → Bool)).map proj =
      PMF.uniformOfFintype (Fin R → Fin S.card → Fin m → Bool) := by
    have hcomp : proj = eCod ∘ (fun f : Fin t × Fin s → Bool => fun q => f (Φ q)) ∘ eDom := rfl
    rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
      Cslib.Probability.PMF.uniformOfFintype_map_equiv eDom,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding Φ,
      Cslib.Probability.PMF.uniformOfFintype_map_equiv eCod]
  let F : (Fin R → Fin S.card → Fin m → Bool) → ℝ := fun Y => ∏ j : Fin R, g (Y j)
  have hpush_exp : (∑ xs : Fin t → Fin s → Bool,
      (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal * F (proj xs)) =
      ∑ Y : Fin R → Fin S.card → Fin m → Bool,
        (PMF.uniformOfFintype (Fin R → Fin S.card → Fin m → Bool) Y).toReal * F Y := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin R → Fin S.card → Fin m → Bool))) (g := proj)
      (fun _ _ => Finset.mem_univ _)
      (fun xs => (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal * F (proj xs))
    rw [← hfib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hcongr : ∑ xs ∈ Finset.univ.filter (fun xs => proj xs = Y),
        (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal * F (proj xs) =
        (∑ xs ∈ Finset.univ.filter (fun xs => proj xs = Y),
          (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal) * F Y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun xs hxs => by rw [(Finset.mem_filter.mp hxs).2]
    rw [hcongr]
    congr 1
    have hY := congrArg (fun μ : PMF _ => (μ Y).toReal) hproj_push
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun xs _ => by
      by_cases h : Y = proj xs <;> simp [h])] at hY
    rw [← hY, Finset.sum_filter]
    refine Finset.sum_congr rfl fun xs _ => by
      by_cases h : proj xs = Y
      · simp [h]
      · simp [h, Ne.symm h]
  change ∑ xs : Fin t → Fin s → Bool,
      (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal * F (proj xs) = _
  rw [hpush_exp]
  have hfac : ∀ Y : Fin R → Fin S.card → Fin m → Bool,
      (PMF.uniformOfFintype (Fin R → Fin S.card → Fin m → Bool) Y).toReal * F Y =
        ∏ j : Fin R,
          ((PMF.uniformOfFintype (Fin S.card → Fin m → Bool) (Y j)).toReal * g (Y j)) := by
    intro Y
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, ← inv_pow]
    have hprod : ∏ _j : Fin R, ((Fintype.card (Fin S.card → Fin m → Bool) : ℝ))⁻¹ =
        ((Fintype.card (Fin S.card → Fin m → Bool) : ℝ))⁻¹ ^ R := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hprod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (y : Fin S.card → Fin m → Bool) =>
    (PMF.uniformOfFintype (Fin S.card → Fin m → Bool) y).toReal * g y)]
  simp

private theorem expect_prod_oddBinMGF_eq_pow {s R m t : ℕ} (π : Fin R × Fin m ↪ Fin s)
    (S : Finset (Fin t)) (lam : ℝ) :
    (∑ xs : Fin t → Fin s → Bool,
      (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
        ∏ j : Fin R, Real.exp (-lam *
          (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
            xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m)) =
      (oddBinMGF m S.card lam) ^ R := by
  rw [oddBinMGF_eq]
  exact expect_prod_block_eq_pow π S (fun y => Real.exp (-lam * (oddBinCount y : ℝ) / (2 : ℝ) ^ m))

private theorem group_nonempty_subsets_by_card {t : ℕ} (f : ℕ → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty, f S.card) =
      ∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) * f w := by
  classical
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
      S.card ∈ Finset.Icc 1 t := fun S hS =>
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hS).2,
      (Finset.card_le_univ S).trans (by simp)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  have hcongr : ∑ S ∈ ((Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty).filter
        (fun S => S.card = w), f S.card =
      ∑ _S ∈ ((Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty).filter
        (fun S => S.card = w), f w :=
    Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : ((Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty).filter
      (fun S => S.card = w) = Finset.powersetCard w (Finset.univ : Finset (Fin t)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨Finset.card_pos.mp (by omega), h⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Union bound over nonempty row subsets `S ⊆ Fin t` for rank deficiency of
`parallelActivationMatrix`. -/
theorem parallel_rank_union_bound {s p m t L : ℕ} (xs : Fin t → Fin s → Bool)
    (Ls : Fin L → ParallelControlLayer s p m) :
    (if (parallelActivationMatrix xs Ls).rank ≠ t then (1 : ℝ) else 0) ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
        if ∀ r : Fin L, ∀ j : Fin p,
          (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
          (1 : ℝ) else 0 := by
  classical
  by_cases hr : (parallelActivationMatrix xs Ls).rank = t
  · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
    have hdep : ∃ c : Fin t → ZMod 2, c ≠ 0 ∧ c ᵥ* parallelActivationMatrix xs Ls = 0 := by
      by_contra hall
      push Not at hall
      exact hr ((rank_eq_row_card_iff_vecMul_eq_zero_general (parallelActivationMatrix xs Ls)).mpr
        fun c hc => by by_contra hne; exact hall c hne hc)
    rcases hdep with ⟨c, hc0, hcX⟩
    let S : Finset (Fin t) := Finset.univ.filter fun i => c i ≠ 0
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hc0; funext i; by_contra hci
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
      rw [hempty] at hi; exact Finset.notMem_empty i hi
    have hSzero : ∀ r : Fin L, ∀ j : Fin p,
        (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 := by
      intro r j
      have hq := congrFun hcX (r, j)
      rw [Matrix.vecMul, dotProduct] at hq
      have hrew : (∑ i : Fin t, c i * parallelActivationMatrix xs Ls i (r, j)) =
          ∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hc1 : c i = 1 := by
            rcases zmod2_eq_zero_or_one (c i) with h | h
            · exact absurd h hci
            · exact h
          simp [hc1, parallelActivationMatrix_apply]
        · intro i _ hiS
          have hci : c i = 0 := by
            by_contra hne; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [hci]
      rw [← hrew]; exact hq
    have h1 : (1 : ℝ) ≤ if ∀ r : Fin L, ∀ j : Fin p,
        (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
        1 else 0 := by simp [hSzero]
    exact h1.trans (Finset.single_le_sum
      (f := fun S : Finset (Fin t) =>
        if ∀ r : Fin L, ∀ j : Fin p,
          (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
          (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne⟩))

/-- **Master Sequential `RMC` Rank Bound (Hoeffding U-statistic Convexity)**:
For any `1 ≤ R'` with `R' * m ≤ s`,
`\Pr[\mathrm{rank}(X(xs, cs)) < t] \le \sum_{w=1}^t \binom{t}{w} M_1(m, w, M / R')^{R'}`. -/
theorem rmc_rank_fail_prob_iid_le {s m t M R' : ℕ} (hm : m ≤ s) (hR' : 1 ≤ R')
    (hR'm : R' * m ≤ s) :
    rmcRankFailProbIID s m t M hm ≤
      ∑ w ∈ Finset.Icc 1 t,
        (Nat.choose t w : ℝ) * (oddBinMGF m w ((M : ℝ) / (R' : ℝ))) ^ R' := by
  classical
  have hR'pos : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast (by omega : 0 < R')
  have hneEmbR : Nonempty (Fin R' × Fin m ↪ Fin s) :=
    ⟨finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hR'm)⟩
  have hEmbR_pos : (0 : ℝ) < (Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin R' × Fin m ↪ Fin s)
  -- Union bound over all nonempty subsets `S ⊆ Fin t`.
  have hunion : ∀ (xs : Fin t → Fin s → Bool) (cs : Fin M → ControlCond s m),
      (if (activationMatrix xs cs).rank ≠ t then (1 : ℝ) else 0) ≤
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
          if ∀ q : Fin M, (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
            (1 : ℝ) else 0 := by
    intro xs cs
    by_cases hr : (activationMatrix xs cs).rank = t
    · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
      have hdep : ∃ c : Fin t → ZMod 2, c ≠ 0 ∧ c ᵥ* activationMatrix xs cs = 0 := by
        by_contra hall
        push Not at hall
        exact hr ((rank_eq_row_card_iff_vecMul_eq_zero (activationMatrix xs cs)).mpr
          fun c hc => by by_contra hne; exact hall c hne hc)
      rcases hdep with ⟨c, hc0, hcX⟩
      let S : Finset (Fin t) := Finset.univ.filter fun i => c i ≠ 0
      have hSne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hc0
        funext i
        by_contra hci
        have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
        rw [hempty] at hi
        exact Finset.notMem_empty i hi
      have hSmem : S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne⟩
      have hSzero : ∀ q : Fin M,
          (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 := by
        intro q
        have hq := congrFun hcX q
        rw [Matrix.vecMul, dotProduct] at hq
        have hrew : (∑ i : Fin t, c i * activationMatrix xs cs i q) =
            ∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
            have hc1 : c i = 1 := by
              rcases zmod2_eq_zero_or_one (c i) with h | h
              · exact absurd h hci
              · exact h
            simp [hc1, activationMatrix_apply]
          · intro i _ hiS
            have hci : c i = 0 := by
              by_contra hne; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp [hci]
        rw [← hrew]; exact hq
      have h1 : (1 : ℝ) ≤ if ∀ q : Fin M,
          (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then 1 else 0 := by
        simp [hSzero]
      exact h1.trans (Finset.single_le_sum
        (f := fun S : Finset (Fin t) =>
          if ∀ q : Fin M, (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
            (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hSmem)
  -- Per-subset expectation over `xs` and `cs`.
  have hsubset_bound : ∀ S : Finset (Fin t),
      (∑ xs : Fin t → Fin s → Bool,
        (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
          ∑ cs : Fin M → ControlCond s m,
            if ∀ q : Fin M, (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
              (rmcControlsPMF hm M cs).toReal
            else 0) ≤
        (oddBinMGF m S.card ((M : ℝ) / (R' : ℝ))) ^ R' := by
    intro S
    have hfixed : ∀ xs : Fin t → Fin s → Bool,
        (∑ cs : Fin M → ControlCond s m,
          if ∀ q : Fin M, (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
            (rmcControlsPMF hm M cs).toReal
          else 0) ≤
          ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
            ∑ π : Fin R' × Fin m ↪ Fin s,
              ∏ j : Fin R', Real.exp (-((M : ℝ) / (R' : ℝ)) *
                (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
                  xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m) := by
      intro xs
      -- Factor over `M` i.i.d. controls.
      have hprodM : (∑ cs : Fin M → ControlCond s m,
          if ∀ q : Fin M, (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
            (rmcControlsPMF hm M cs).toReal
          else 0) =
          (∑ c : ControlCond s m,
            if (∑ i ∈ S, if c.matches (xs i) then (1 : ZMod 2) else 0) = 0 then
              (controlCondPMF hm c).toReal
            else 0) ^ M := by
        have hrew : ∀ cs : Fin M → ControlCond s m,
            (if ∀ q : Fin M, (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
              (rmcControlsPMF hm M cs).toReal
            else 0) =
            ∏ q : Fin M,
              if (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                (controlCondPMF hm (cs q)).toReal
              else 0 := by
          intro cs
          by_cases hall : ∀ q : Fin M,
              (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0
          · simp only [hall, implies_true, ↓reduceIte, rmcControlsPMF,
              Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
          · simp only [hall, ↓reduceIte]
            push Not at hall
            rcases hall with ⟨q₀, hq₀⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp only [hq₀, ↓reduceIte])).symm
        simp_rw [hrew]
        rw [← Fintype.prod_sum (fun (_ : Fin M) (c : ControlCond s m) =>
          if (∑ i ∈ S, if c.matches (xs i) then (1 : ZMod 2) else 0) = 0 then
            (controlCondPMF hm c).toReal
          else 0)]
        simp
      rw [hprodM, single_control_parity_zero_prob hm xs S]
      let f : (Fin m ↪ Fin s) → ℝ := fun e =>
        (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
          xs ((S.equivFin.symm r).1) (e k)) : ℝ) / (2 : ℝ) ^ m
      let avg : ℝ := ((Fintype.card (Fin m ↪ Fin s) : ℝ))⁻¹ * ∑ e : Fin m ↪ Fin s, f e
      have havg_nn : 0 ≤ 1 - avg := by
        have h1 : (0 : ℝ) ≤ ∑ c : ControlCond s m,
            if (∑ i ∈ S, if c.matches (xs i) then (1 : ZMod 2) else 0) = 0 then
              (controlCondPMF hm c).toReal
            else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]
        rwa [single_control_parity_zero_prob hm xs S] at h1
      have hexpM : (1 - avg) ^ M ≤ Real.exp (-(M : ℝ) * avg) := by
        calc
          (1 - avg) ^ M ≤ (Real.exp (-avg)) ^ M :=
            pow_le_pow_left₀ havg_nn (by linarith [Real.add_one_le_exp (-avg)]) M
          _ = Real.exp (-(M : ℝ) * avg) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hsymm : avg = ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
          ∑ π : Fin R' × Fin m ↪ Fin s, ((R' : ℝ))⁻¹ * ∑ j : Fin R', f (blockProj j π) := by
        have hper_j : ∀ j : Fin R',
            avg = ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
              ∑ π : Fin R' × Fin m ↪ Fin s, f (blockProj j π) :=
          fun j => (avg_blockProj_eq_avg_embedding hR'm j f).symm
        calc
          avg = ((R' : ℝ))⁻¹ * ∑ _j : Fin R', avg := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hR'pos.ne']
          _ = ((R' : ℝ))⁻¹ * ∑ j : Fin R',
                (((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
                  ∑ π : Fin R' × Fin m ↪ Fin s, f (blockProj j π)) := by
            congr 1; exact Finset.sum_congr rfl fun j _ => hper_j j
          _ = ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
                ∑ π : Fin R' × Fin m ↪ Fin s, ((R' : ℝ))⁻¹ * ∑ j : Fin R', f (blockProj j π) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
            ring
      have hjensen : Real.exp (-(M : ℝ) * avg) ≤
          ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
            ∑ π : Fin R' × Fin m ↪ Fin s,
              Real.exp (-(M : ℝ) * (((R' : ℝ))⁻¹ * ∑ j : Fin R', f (blockProj j π))) := by
        let w : (Fin R' × Fin m ↪ Fin s) → ℝ :=
          fun _ => ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹
        have hw1 : ∑ π : Fin R' × Fin m ↪ Fin s, w π = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hEmbR_pos.ne']
        have hcvx := convexOn_exp.map_sum_le (t := Finset.univ) (w := w)
          (p := fun π => -(M : ℝ) * (((R' : ℝ))⁻¹ * ∑ j : Fin R', f (blockProj j π)))
          (fun _ _ => by positivity) hw1 (fun _ _ => Set.mem_univ _)
        have harg : ∑ π : Fin R' × Fin m ↪ Fin s,
            w π • (-(M : ℝ) * (((R' : ℝ))⁻¹ * ∑ j : Fin R', f (blockProj j π))) =
            -(M : ℝ) * avg := by
          rw [hsymm]
          simp only [w, smul_eq_mul, ← Finset.mul_sum]
          ring
        rw [harg] at hcvx
        simpa [w, smul_eq_mul, ← Finset.mul_sum] using hcvx
      calc
        (1 - avg) ^ M ≤ Real.exp (-(M : ℝ) * avg) := hexpM
        _ ≤ ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
              ∑ π : Fin R' × Fin m ↪ Fin s,
                Real.exp (-(M : ℝ) * (((R' : ℝ))⁻¹ * ∑ j : Fin R', f (blockProj j π))) := hjensen
        _ = ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
              ∑ π : Fin R' × Fin m ↪ Fin s,
                ∏ j : Fin R', Real.exp (-((M : ℝ) / (R' : ℝ)) *
                  (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
                    xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m) := by
          congr 1
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change -(M : ℝ) * ((R' : ℝ)⁻¹ * ((oddBinCount (fun r : Fin S.card => fun k : Fin m =>
              xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m)) =
            -((M : ℝ) / (R' : ℝ)) * (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
              xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m
          ring
    calc
      ∑ xs : Fin t → Fin s → Bool,
          (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
            (∑ cs : Fin M → ControlCond s m,
              if ∀ q : Fin M, (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                (rmcControlsPMF hm M cs).toReal
              else 0)
        ≤ ∑ xs : Fin t → Fin s → Bool,
            (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
              (((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
                ∑ π : Fin R' × Fin m ↪ Fin s,
                  ∏ j : Fin R', Real.exp (-((M : ℝ) / (R' : ℝ)) *
                    (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
                      xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m)) :=
          Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hfixed xs) ENNReal.toReal_nonneg
      _ = ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
            ∑ π : Fin R' × Fin m ↪ Fin s,
              ∑ xs : Fin t → Fin s → Bool,
                (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
                  ∏ j : Fin R', Real.exp (-((M : ℝ) / (R' : ℝ)) *
                    (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
                      xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m) := by
          simp_rw [← mul_assoc, mul_comm _ (((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹),
            mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ((Fintype.card (Fin R' × Fin m ↪ Fin s) : ℝ))⁻¹ *
            ∑ _π : Fin R' × Fin m ↪ Fin s, (oddBinMGF m S.card ((M : ℝ) / (R' : ℝ))) ^ R' := by
          congr 1
          exact Finset.sum_congr rfl fun π _ =>
            expect_prod_oddBinMGF_eq_pow π S ((M : ℝ) / (R' : ℝ))
      _ = (oddBinMGF m S.card ((M : ℝ) / (R' : ℝ))) ^ R' := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hEmbR_pos.ne']
  -- Combine union bound and group subsets by cardinality `w ∈ Icc 1 t`.
  have hstep1 : rmcRankFailProbIID s m t M hm ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
        (oddBinMGF m S.card ((M : ℝ) / (R' : ℝ))) ^ R' := by
    calc
      rmcRankFailProbIID s m t M hm
        ≤ ∑ xs : Fin t → Fin s → Bool,
            (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
              ∑ cs : Fin M → ControlCond s m,
                (rmcControlsPMF hm M cs).toReal *
                  ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
                    if ∀ q : Fin M,
                      (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                      (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine Finset.sum_le_sum fun cs _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hunion xs cs)
            (ENNReal.toReal_nonneg (a := rmcControlsPMF hm M cs))
          by_cases h : (activationMatrix xs cs).rank ≠ t <;> simpa [h] using h1
      _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
            ∑ xs : Fin t → Fin s → Bool,
              (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
                ∑ cs : Fin M → ControlCond s m,
                  if ∀ q : Fin M,
                    (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                    (rmcControlsPMF hm M cs).toReal
                  else 0 := by
          have hinner_comm : ∀ xs : Fin t → Fin s → Bool,
              (∑ cs : Fin M → ControlCond s m,
                (rmcControlsPMF hm M cs).toReal *
                  ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
                    if ∀ q : Fin M,
                      (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                      (1 : ℝ) else 0) =
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
                ∑ cs : Fin M → ControlCond s m,
                  if ∀ q : Fin M,
                    (∑ i ∈ S, if (cs q).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                    (rmcControlsPMF hm M cs).toReal
                  else 0 := by
            intro xs
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun cs _ => by
              split_ifs <;> simp
          simp_rw [hinner_comm, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
            (oddBinMGF m S.card ((M : ℝ) / (R' : ℝ))) ^ R' :=
          Finset.sum_le_sum fun S _ => hsubset_bound S
  exact hstep1.trans_eq (group_nonempty_subsets_by_card fun w =>
    (oddBinMGF m w ((M : ℝ) / (R' : ℝ))) ^ R')

/-- Exact probability that a single uniform parallel layer `L : ParallelControlLayer s p m` gives
zero parity on row subset `S` across all `p` parallel blocks. -/
theorem single_parallel_layer_parity_zero_prob {s p m t : ℕ} (hpm : p * m ≤ s)
    (xs : Fin t → Fin s → Bool) (S : Finset (Fin t)) :
    (∑ L : ParallelControlLayer s p m,
      if ∀ j : Fin p, (∑ i ∈ S, if (L.cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
        (parallelLayerPMF hpm L).toReal
      else 0) =
      ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ *
        ∑ π : Fin p × Fin m ↪ Fin s,
          ∏ j : Fin p,
            (1 - (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
              xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m) := by
  classical
  have hcardB : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hneP : Nonempty (ParallelControlLayer s p m) := nonemptyParallelControlLayer hpm
  have hcardL : Fintype.card (ParallelControlLayer s p m) =
      Fintype.card (Fin p × Fin m ↪ Fin s) * (2 ^ m) ^ p := by
    rw [Fintype.card_congr (parallelControlLayerEquiv s p m), Fintype.card_prod, Fintype.card_fun,
      hcardB, Fintype.card_fin]
  rw [← Fintype.sum_equiv (parallelControlLayerEquiv s p m).symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hpmf : ∀ pat : Fin p → Fin m → Bool,
      (parallelLayerPMF hpm ⟨π, pat⟩).toReal =
        ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ * ∏ _j : Fin p, ((2 : ℝ) ^ m)⁻¹ := by
    intro pat
    rw [parallelLayerPMF, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcardL, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_inv, ← inv_pow,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrew : ∀ pat : Fin p → Fin m → Bool,
      (if ∀ j : Fin p, (∑ i ∈ S, if ((ParallelControlLayer.mk π pat).cond j).matches (xs i) then
          (1 : ZMod 2) else 0) = 0 then
        (parallelLayerPMF hpm ⟨π, pat⟩).toReal
      else 0) =
      ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ *
        ∏ j : Fin p,
          if (∑ i ∈ S, if (ControlCond.mk (blockProj j π) (pat j)).matches (xs i) then
              (1 : ZMod 2) else 0) = 0 then
            ((2 : ℝ) ^ m)⁻¹
          else 0 := by
    intro pat
    by_cases hall : ∀ j : Fin p,
        (∑ i ∈ S, if (ControlCond.mk (blockProj j π) (pat j)).matches (xs i) then
          (1 : ZMod 2) else 0) = 0
    · have hall' : ∀ j : Fin p,
          (∑ i ∈ S, if ((ParallelControlLayer.mk π pat).cond j).matches (xs i) then
            (1 : ZMod 2) else 0) = 0 := hall
      simp only [hall', hall, implies_true, ↓reduceIte, hpmf pat]
    · have hall' : ¬∀ j : Fin p,
          (∑ i ∈ S, if ((ParallelControlLayer.mk π pat).cond j).matches (xs i) then
            (1 : ZMod 2) else 0) = 0 := hall
      simp only [hall', ↓reduceIte]
      push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte]), mul_zero]
  trans ∑ pat : Fin p → Fin m → Bool,
      ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ *
        ∏ j : Fin p,
          if (∑ i ∈ S, if (ControlCond.mk (blockProj j π) (pat j)).matches (xs i) then
              (1 : ZMod 2) else 0) = 0 then
            ((2 : ℝ) ^ m)⁻¹
          else 0
  · exact Finset.sum_congr rfl fun pat _ => hrew pat
  · rw [← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun (j : Fin p) (b : Fin m → Bool) =>
      if (∑ i ∈ S, if (ControlCond.mk (blockProj j π) b).matches (xs i) then
          (1 : ZMod 2) else 0) = 0 then
        ((2 : ℝ) ^ m)⁻¹
      else 0)]
    refine Finset.prod_congr rfl fun j _ => ?_
    let y : Fin S.card → Fin m → Bool := fun r k => xs ((S.equivFin.symm r).1) (π (j, k))
    have hsum_eq : ∀ b : Fin m → Bool,
        (∑ i ∈ S, if (ControlCond.mk (blockProj j π) b).matches (xs i) then (1 : ZMod 2) else 0) =
          ∑ r : Fin S.card, if y r = b then (1 : ZMod 2) else 0 := by
      intro b
      rw [← Finset.sum_attach S, ← Finset.univ_eq_attach]
      rw [← Fintype.sum_equiv S.equivFin.symm
        (fun r : Fin S.card => if y r = b then (1 : ZMod 2) else 0)
        (fun i : S => if (ControlCond.mk (blockProj j π) b).matches (xs i.1) then
          (1 : ZMod 2) else 0)]
      intro r
      have hiff : (y r = b) ↔
          ((ControlCond.mk (blockProj j π) b).matches (xs (S.equivFin.symm r).1) = true) := by
        rw [ControlCond.matches_eq_true_iff, funext_iff]; rfl
      by_cases h : y r = b
      · simp [h, hiff.mp h]
      · have h' : (ControlCond.mk (blockProj j π) b).matches (xs (S.equivFin.symm r).1) = false :=
          Bool.eq_false_iff.mpr (mt hiff.mpr h)
        simp [h, h']
    let A := Finset.univ.filter fun b : Fin m → Bool =>
      (∑ i ∈ S, if (ControlCond.mk (blockProj j π) b).matches (xs i) then (1 : ZMod 2) else 0) = 0
    let B := Finset.univ.filter fun b : Fin m → Bool =>
      (∑ r : Fin S.card, if y r = b then (1 : ZMod 2) else 0) ≠ 0
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro b hA hB
      have h1 := (Finset.mem_filter.mp hA).2
      have h2 := (Finset.mem_filter.mp hB).2
      rw [hsum_eq b] at h1
      exact h2 h1
    have hunion : A ∪ B = Finset.univ := by
      ext b
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        hsum_eq b, iff_true]
      exact em _
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hcardB] at hadd
    have hle : oddBinCount y ≤ 2 ^ m := oddBinCount_le y
    have hAcard : A.card = 2 ^ m - oddBinCount y := by
      rw [oddBinCount_eq]; change A.card = 2 ^ m - B.card; omega
    have hsumA : (∑ b : Fin m → Bool,
        if (∑ i ∈ S, if (ControlCond.mk (blockProj j π) b).matches (xs i) then
            (1 : ZMod 2) else 0) = 0 then ((2 : ℝ) ^ m)⁻¹ else 0) =
        (A.card : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsumA, hAcard, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    field_simp [h2pos.ne']
    rfl

/-- **Master Parallel `pRMC` Rank Bound (Jensen on `u ↦ u^L`)**:
For any `p * m ≤ s` and `L : ℕ`,
`\Pr[\mathrm{rank}(X_{\mathrm{par}}(xs, Ls)) < t] \le \sum_{w=1}^t \binom{t}{w} M_1(m, w, L)^p`. -/
theorem prmc_rank_fail_prob_iid_le {s p m t L : ℕ} (hpm : p * m ≤ s) :
    prmcRankFailProbIID s p m t L hpm ≤
      ∑ w ∈ Finset.Icc 1 t,
        (Nat.choose t w : ℝ) * (oddBinMGF m w (L : ℝ)) ^ p := by
  classical
  have hneEmb : Nonempty (Fin p × Fin m ↪ Fin s) :=
    ⟨finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hpm)⟩
  have hEmb_pos : (0 : ℝ) < (Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin p × Fin m ↪ Fin s)
  have hcardB : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  -- Union bound over all nonempty subsets `S ⊆ Fin t`.
  have hunion := @parallel_rank_union_bound s p m t L
  -- Per-subset bound via Jensen on `u ↦ u^L`.
  have hsubset_bound : ∀ S : Finset (Fin t),
      (∑ xs : Fin t → Fin s → Bool,
        (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
          ∑ Ls : Fin L → ParallelControlLayer s p m,
            if ∀ r : Fin L, ∀ j : Fin p,
              (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
              (prmcLayersPMF hpm L Ls).toReal
            else 0) ≤
        (oddBinMGF m S.card (L : ℝ)) ^ p := by
    intro S
    have hfixed : ∀ xs : Fin t → Fin s → Bool,
        (∑ Ls : Fin L → ParallelControlLayer s p m,
          if ∀ r : Fin L, ∀ j : Fin p,
            (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
            (prmcLayersPMF hpm L Ls).toReal
          else 0) ≤
          ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ *
            ∑ π : Fin p × Fin m ↪ Fin s,
              ∏ j : Fin p, Real.exp (-(L : ℝ) *
                (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
                  xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m) := by
      intro xs
      have hprodL : (∑ Ls : Fin L → ParallelControlLayer s p m,
          if ∀ r : Fin L, ∀ j : Fin p,
            (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
            (prmcLayersPMF hpm L Ls).toReal
          else 0) =
          (∑ Ly : ParallelControlLayer s p m,
            if ∀ j : Fin p,
              (∑ i ∈ S, if (Ly.cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
              (parallelLayerPMF hpm Ly).toReal
            else 0) ^ L := by
        have hrew : ∀ Ls : Fin L → ParallelControlLayer s p m,
            (if ∀ r : Fin L, ∀ j : Fin p,
              (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
              (prmcLayersPMF hpm L Ls).toReal
            else 0) =
            ∏ r : Fin L,
              if ∀ j : Fin p,
                (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                (parallelLayerPMF hpm (Ls r)).toReal
              else 0 := by
          intro Ls
          by_cases hall : ∀ r : Fin L, ∀ j : Fin p,
              (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0
          · simp only [hall, implies_true, ↓reduceIte, prmcLayersPMF,
              Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
          · simp only [hall, ↓reduceIte]
            push Not at hall
            rcases hall with ⟨r₀, j₀, hr₀⟩
            have hnot : ¬∀ j : Fin p,
                (∑ i ∈ S, if ((Ls r₀).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 :=
              fun h => hr₀ (h j₀)
            exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp only [hnot, ↓reduceIte])).symm
        simp_rw [hrew]
        rw [← Fintype.prod_sum (fun (_ : Fin L) (Ly : ParallelControlLayer s p m) =>
          if ∀ j : Fin p,
            (∑ i ∈ S, if (Ly.cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
            (parallelLayerPMF hpm Ly).toReal
          else 0)]
        simp
      rw [hprodL, single_parallel_layer_parity_zero_prob hpm xs S]
      let g : (Fin p × Fin m ↪ Fin s) → ℝ := fun π =>
        ∏ j : Fin p, (1 - (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
          xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m)
      have hg_nn : ∀ π : Fin p × Fin m ↪ Fin s, 0 ≤ g π := fun π =>
        Finset.prod_nonneg fun j _ => by
          have hle : oddBinCount (fun r : Fin S.card => fun k : Fin m =>
              xs ((S.equivFin.symm r).1) (π (j, k))) ≤ 2 ^ m := oddBinCount_le _
          have hler : (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
              xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m ≤ 1 :=
            (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
          linarith
      let w : (Fin p × Fin m ↪ Fin s) → ℝ :=
        fun _ => ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹
      have hw1 : ∑ π : Fin p × Fin m ↪ Fin s, w π = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hEmb_pos.ne']
      have hjensen := (convexOn_pow L).map_sum_le (t := Finset.univ) (w := w) (p := g)
        (fun _ _ => by positivity) hw1 (fun π _ => Set.mem_Ici.mpr (hg_nn π))
      have harg : ∑ π : Fin p × Fin m ↪ Fin s, w π • g π =
          ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ * ∑ π, g π := by
        simp [w, smul_eq_mul, ← Finset.mul_sum]
      rw [harg] at hjensen
      have hjensen' : (((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ * ∑ π, g π) ^ L ≤
          ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ * ∑ π, (g π) ^ L := by
        simpa [w, smul_eq_mul, ← Finset.mul_sum] using hjensen
      refine hjensen'.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => ?_)
        (by positivity))
      change (∏ j : Fin p, (1 - (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
        xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m)) ^ L ≤ _
      rw [← Finset.prod_pow]
      gcongr with j _
      · intro j _
        have hle : oddBinCount (fun r : Fin S.card => fun k : Fin m =>
            xs ((S.equivFin.symm r).1) (π (j, k))) ≤ 2 ^ m := oddBinCount_le _
        have hler : (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
            xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
        exact pow_nonneg (by linarith) L
      · let u : ℝ := (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
            xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m
        have hterm_nn : 0 ≤ 1 - u := by
          have hle : oddBinCount (fun r : Fin S.card => fun k : Fin m =>
              xs ((S.equivFin.symm r).1) (π (j, k))) ≤ 2 ^ m := oddBinCount_le _
          have hler : u ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
          linarith
        calc
          (1 - u) ^ L ≤ (Real.exp (-u)) ^ L :=
              pow_le_pow_left₀ hterm_nn (by linarith [Real.add_one_le_exp (-u)]) L
          _ = Real.exp (-(L : ℝ) * (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
                xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m) := by
              rw [← Real.exp_nat_mul]; congr 1; simp only [u]; ring
    calc
      ∑ xs : Fin t → Fin s → Bool,
          (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
            (∑ Ls : Fin L → ParallelControlLayer s p m,
              if ∀ r : Fin L, ∀ j : Fin p,
                (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                (prmcLayersPMF hpm L Ls).toReal
              else 0)
        ≤ ∑ xs : Fin t → Fin s → Bool,
            (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
              (((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ *
                ∑ π : Fin p × Fin m ↪ Fin s,
                  ∏ j : Fin p, Real.exp (-(L : ℝ) *
                    (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
                      xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m)) :=
          Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hfixed xs) ENNReal.toReal_nonneg
      _ = ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ *
            ∑ π : Fin p × Fin m ↪ Fin s,
              ∑ xs : Fin t → Fin s → Bool,
                (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
                  ∏ j : Fin p, Real.exp (-(L : ℝ) *
                    (oddBinCount (fun r : Fin S.card => fun k : Fin m =>
                      xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ m) := by
          simp_rw [← mul_assoc, mul_comm _ (((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹),
            mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ((Fintype.card (Fin p × Fin m ↪ Fin s) : ℝ))⁻¹ *
            ∑ _π : Fin p × Fin m ↪ Fin s, (oddBinMGF m S.card (L : ℝ)) ^ p := by
          congr 1
          exact Finset.sum_congr rfl fun π _ => expect_prod_oddBinMGF_eq_pow π S (L : ℝ)
      _ = (oddBinMGF m S.card (L : ℝ)) ^ p := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hEmb_pos.ne']
  -- Combine union bound and group by `w = S.card`.
  have hstep1 : prmcRankFailProbIID s p m t L hpm ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
        (oddBinMGF m S.card (L : ℝ)) ^ p := by
    calc
      prmcRankFailProbIID s p m t L hpm
        ≤ ∑ xs : Fin t → Fin s → Bool,
            (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
              ∑ Ls : Fin L → ParallelControlLayer s p m,
                (prmcLayersPMF hpm L Ls).toReal *
                  ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
                    if ∀ r : Fin L, ∀ j : Fin p,
                      (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0
                    then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine Finset.sum_le_sum fun Ls _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hunion xs Ls)
            (ENNReal.toReal_nonneg (a := prmcLayersPMF hpm L Ls))
          by_cases h : (parallelActivationMatrix xs Ls).rank ≠ t <;> simpa [h] using h1
      _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
            ∑ xs : Fin t → Fin s → Bool,
              (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
                ∑ Ls : Fin L → ParallelControlLayer s p m,
                  if ∀ r : Fin L, ∀ j : Fin p,
                    (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                    (prmcLayersPMF hpm L Ls).toReal
                  else 0 := by
          have hinner_comm : ∀ xs : Fin t → Fin s → Bool,
              (∑ Ls : Fin L → ParallelControlLayer s p m,
                (prmcLayersPMF hpm L Ls).toReal *
                  ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
                    if ∀ r : Fin L, ∀ j : Fin p,
                      (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0
                    then (1 : ℝ) else 0) =
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
                ∑ Ls : Fin L → ParallelControlLayer s p m,
                  if ∀ r : Fin L, ∀ j : Fin p,
                    (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                    (prmcLayersPMF hpm L Ls).toReal
                  else 0 := by
            intro xs
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun Ls _ => by
              split_ifs <;> simp
          simp_rw [hinner_comm, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
            (oddBinMGF m S.card (L : ℝ)) ^ p :=
          Finset.sum_le_sum fun S _ => hsubset_bound S
  exact hstep1.trans_eq (group_nonempty_subsets_by_card fun w => (oddBinMGF m w (L : ℝ)) ^ p)

end Papers.arxiv_2411_03974

end

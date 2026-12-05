module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mackenzie, Abdallah Saffidine,
   "Refuting the Direct Sum Conjecture for Total Functions in Deterministic Communication
   Complexity", arXiv:2411.19003, https://arxiv.org/abs/2411.19003. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19003.LowerBound
import CslibFrontier.Computability.Communication.Announce
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound Proof and Refutation of the Direct Sum Conjecture

This module formalizes Section 5 (`section:UB`) and Theorem 2.7 (`th:main`) of `arXiv:2411.19003`:

- Transposition invariance of direct-sum complexity (`ecomplexityFun_directSum_swap`,
  Observation `obs:transds`).
- Fiber decomposition `gammaFiber`, `gammaPartition`, and projection maps `sigmaProj`, `tauProj`
  (Definitions 5.3–5.5, `def:sigmaTauUB`), with the subgame identity `directSum_funcInterlace_eq`
  (Lemma `lem:subgameLemma`).
- One-round direct-sum upper bound (`ecomplexityFun_directSum_funcInterlace_le`,
  `funCommComplexity_directSum_interlace_le`, Theorem `thm:OneRoundUpper`):
  `D(f⟨κ⟩^l) ≤ D(f^l) + ⌈l log₂ κ⌉`.
- Upper bound on the direct sum of the alternating game family (`phiSeq_directSum_upper_bound`,
  Corollary `cor:upper-bound-phi`): `D(φ_i^{178 h}) ≤ 178 h + i (178 k h - h)`.
- Refutation of the Direct Sum Conjecture (`exists_directSum_refutation`, Theorem `th:main`;
  `not_directSumConjecture : ¬ DirectSumConjecture`).
- Additive comparison consequence (`phiSeq_directSum_178_le`, Theorem `theorem:multForm`):
  `D(φ_i^{178}) ≤ 178 D(φ_i) + 177`.
- Joint non-vacuity witnesses for `PartialProtocol` and the hypotheses of `induction_step_general`.
-/

public section

namespace Papers.arxiv_2411_19003

open Cslib Cslib.Communication Finset

/-! ### Direct-Sum Upper Bound Machinery (Section 5.1) -/

/-- Observation `obs:transds` (`main.tex:3957-3961`):
direct-sum communication complexity is invariant under transposition, `D(f^l) = D((fᵀ)^l)`. -/
theorem ecomplexityFun_directSum_swap {X Y Z : Type*} (l : ℕ) (f : X → Y → Z) :
    Protocol.ecomplexityFun (directSum l (fun y x ↦ f x y)) =
      Protocol.ecomplexityFun (directSum l f) :=
  Protocol.ecomplexityFun_swap (directSum l f)

/-- Natural-number direct-sum transposition invariance for `BoolGame`. -/
theorem funCommComplexity_directSum_transpose (l : ℕ) (g : BoolGame) :
    funCommComplexity (directSum l g.transpose.val) = funCommComplexity (directSum l g.val) := by
  rw [← ENat.natCast_inj, coe_funCommComplexity_directSum, coe_funCommComplexity_directSum]
  exact ecomplexityFun_directSum_swap l g.val

/-- Fiber `γ_{X'}(u)` of Alice's direct-sum inputs having component tuple `u : Fin l → Fin κ`
(Definition 5.3, `main.tex:3964-3979`). -/
def gammaFiber (X : Type*) {κ l : ℕ} (u : Fin l → Fin κ) : Set (Fin l → Fin κ × X) :=
  { x | ∀ i : Fin l, (x i).1 = u i }

/-- The partition `Γ_{X'} = {γ_{X'}(u) | u ∈ [κ]^l}` (Definition 5.4, `main.tex:3982-3993`). -/
def gammaPartition (X : Type*) (κ l : ℕ) : Set (Set (Fin l → Fin κ × X)) :=
  Set.range (gammaFiber X (κ := κ) (l := l))

/-- Alice's projection map `σ : (Fin κ × X)^l → X^l` (Definition `def:sigmaTauUB`). -/
@[expose] def sigmaProj {X : Type*} {κ l : ℕ} (x : Fin l → Fin κ × X) : Fin l → X :=
  fun i ↦ (x i).2

/-- Bob's projection map `τ_u : (Y^κ)^l → Y^l` (Definition `def:sigmaTauUB`). -/
@[expose] def tauProj {Y : Type*} {κ l : ℕ} (u : Fin l → Fin κ) (y : Fin l → Fin κ → Y) :
    Fin l → Y :=
  fun i ↦ y i (u i)

/-- Lemma `lem:subgameLemma` (`main.tex:4024-4060`):
for `x ∈ γ_{X'}(u)` and `y ∈ (Y^κ)^l`, `(f⟨κ⟩)^l(x, y) = f^l(σ(x), τ_u(y))`. -/
theorem directSum_funcInterlace_eq {X Y : Type*} {κ l : ℕ} (f : X → Y → Bool)
    (u : Fin l → Fin κ) {x : Fin l → Fin κ × X} (hx : x ∈ gammaFiber X u)
    (y : Fin l → Fin κ → Y) :
    directSum l (funcInterlace f κ) x y = directSum l f (sigmaProj x) (tauProj u y) := by
  funext i
  simp only [directSum_apply, funcInterlace_apply, sigmaProj, tauProj, hx i]

/-- Exact equality `Nat.clog 2 (κ ^ l) = ⌈l * log₂ κ⌉₊` for `1 ≤ κ`. -/
theorem nat_clog_pow_eq_ceil_logb {κ l : ℕ} (hκ : 1 ≤ κ) :
    Nat.clog 2 (κ ^ l) = ⌈(l : ℝ) * Real.logb 2 (κ : ℝ)⌉₊ := by
  have hκR : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hpow_pos : (0 : ℝ) < (κ : ℝ) ^ l := pow_pos hκR l
  have hlog_eq : (l : ℝ) * Real.logb 2 (κ : ℝ) = Real.logb 2 ((κ : ℝ) ^ l) := by
    rw [Real.logb_pow]
  rw [hlog_eq]
  refine le_antisymm ?_ ?_
  · apply Nat.clog_le_of_le_pow
    have h1 : Real.logb 2 ((κ : ℝ) ^ l) ≤ (⌈Real.logb 2 ((κ : ℝ) ^ l)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (κ : ℝ) ^ l ≤ (2 : ℝ) ^ ⌈Real.logb 2 ((κ : ℝ) ^ l)⌉₊ := by
      have hpow2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
      rw [Real.rpow_logb (by norm_num) (by norm_num) hpow_pos, Real.rpow_natCast] at hpow2
      exact hpow2
    exact_mod_cast h2
  · apply Nat.ceil_le.mpr
    have h1 : κ ^ l ≤ 2 ^ Nat.clog 2 (κ ^ l) := Nat.le_pow_clog (by norm_num) (κ ^ l)
    have h2 : (κ : ℝ) ^ l ≤ (2 : ℝ) ^ Nat.clog 2 (κ ^ l) := by exact_mod_cast h1
    have hlog := (Real.logb_le_logb (b := 2) (by norm_num) hpow_pos (by positivity)).mpr h2
    simpa [Real.logb_pow] using hlog

/-- Theorem `thm:OneRoundUpper` (`main.tex:4063-4089`), in `ℕ∞` for functional interlacing:
for `1 ≤ κ`, `D(f⟨κ⟩^l) ≤ D(f^l) + ⌈l log₂ κ⌉₊`. -/
theorem ecomplexityFun_directSum_funcInterlace_le {X Y : Type*} {κ l : ℕ}
    (hκ : 1 ≤ κ) (f : X → Y → Bool) :
    Protocol.ecomplexityFun (directSum l (funcInterlace f κ)) ≤
      Protocol.ecomplexityFun (directSum l f) + (⌈(l : ℝ) * Real.logb 2 (κ : ℝ)⌉₊ : ℕ∞) := by
  rw [← nat_clog_pow_eq_ceil_logb hκ]
  cases h : Protocol.ecomplexityFun (directSum l f) using ENat.recTopCoe with
  | top => simp
  | coe d =>
    obtain ⟨p, hp_run, hp_depth⟩ := Protocol.ecomplexityFun_le_iff.mp h.le
    have : Nonempty (Fin l → Fin κ) := ⟨fun _ ↦ ⟨0, hκ⟩⟩
    obtain ⟨pA, hpA_depth, hpA_run⟩ := Protocol.exists_run_eq_left
      (X := Fin l → Fin κ × X) (Y := Fin l → Fin κ → Y) (fun x i ↦ (x i).1)
    let q : Protocol (Fin l → Fin κ × X) (Fin l → Fin κ → Y) (Fin l → Bool) :=
      pA.bind fun u ↦ p.comap sigmaProj (tauProj u)
    have hq_run : q.run = directSum l (funcInterlace f κ) := by
      funext x y
      simp only [q, Protocol.run_bind, hpA_run, Protocol.run_comap, hp_run]
      exact (directSum_funcInterlace_eq f (fun i ↦ (x i).1) (fun _ ↦ rfl) y).symm
    have hq_depth : q.depth ≤ d + Nat.clog 2 (κ ^ l) := by
      have hb := Protocol.depth_bind_le (p := pA) (q := fun u ↦ p.comap sigmaProj (tauProj u))
        (d := d) fun u ↦ by simpa using hp_depth
      have hcard : Fintype.card (Fin l → Fin κ) = κ ^ l := by simp
      rw [hcard] at hpA_depth
      dsimp only [q]
      omega
    exact (Protocol.ecomplexityFun_le_depth hq_run).trans (by exact_mod_cast hq_depth)

/-- Theorem `thm:OneRoundUpper` (`main.tex:4063-4089`) for finite `BoolGame` matrix interlacing:
for `1 ≤ κ`, `D(A⟨κ⟩^l) ≤ D(A^l) + ⌈l log₂ κ⌉₊`. -/
theorem funCommComplexity_directSum_interlace_le (A : BoolGame) {κ l : ℕ} (hκ : 1 ≤ κ) :
    funCommComplexity (directSum l (A.interlace κ).val) ≤
      funCommComplexity (directSum l A.val) + ⌈(l : ℝ) * Real.logb 2 (κ : ℝ)⌉₊ := by
  rw [← ENat.natCast_le_natCast, Nat.cast_add, coe_funCommComplexity_directSum,
    coe_funCommComplexity_directSum]
  have hcomap : Protocol.ecomplexityFun (directSum l (A.interlace κ).val) ≤
      Protocol.ecomplexityFun (directSum l (funcInterlace A.val κ)) := by
    have hfun : directSum l (A.interlace κ).val = fun x y ↦
        directSum l (funcInterlace A.val κ)
          (fun i ↦ rowBlockEquiv A.rows κ (x i))
          (fun i ↦ baseNEquiv A.cols κ (y i)) := by
      funext x y i
      exact A.interlace_eq_funcInterlace κ (x i) (y i)
    rw [hfun]
    exact Protocol.ecomplexityFun_comap_le _ _ _
  exact hcomap.trans (ecomplexityFun_directSum_funcInterlace_le hκ A.val)

/-! ### Refutation of the Direct Sum Conjecture (Section 5.2 & Theorem `th:main`) -/

/-- Exact direct-sum complexity of `φ₀`: `D(φ₀^l) = l`. -/
theorem funCommComplexity_directSum_phiZero (l : ℕ) :
    funCommComplexity (directSum l phiZero.val) = l := by
  rw [← ENat.natCast_inj, coe_funCommComplexity_directSum]
  refine le_antisymm ?_ ?_
  · -- Upper bound: Bob announces the l output bits directly
    obtain ⟨pB, hpB_depth, hpB_run⟩ := Protocol.exists_run_eq_right
      (X := Fin l → Fin phiZero.rows) (Y := Fin l → Fin phiZero.cols)
      (fun y i ↦ phiZero.val ⟨0, by decide⟩ (y i))
    have hrun : pB.run = directSum l phiZero.val := by
      funext x y
      rw [hpB_run]
      funext i
      have hx0 : x i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (x i).isLt)
      simp [directSum_apply, hx0]
    have hcard : Fintype.card (Fin l → Bool) = 2 ^ l := by simp
    rw [hcard, Nat.clog_pow _ _ (by norm_num)] at hpB_depth
    exact (Protocol.ecomplexityFun_le_depth hrun).trans (by exact_mod_cast hpB_depth)
  · -- Lower bound: directSum l phiZero.val takes all 2^l distinct outputs
    refine Protocol.le_ecomplexityFun_iff.mpr fun p hp ↦ ?_
    let x0 : Fin l → Fin phiZero.rows := fun _ ↦ ⟨0, by decide⟩
    let enc : (Fin l → Bool) → (Fin l → Fin phiZero.cols) :=
      fun b i ↦ if b i then ⟨0, by decide⟩ else ⟨1, by decide⟩
    have hval : ∀ b : Fin l → Bool, p.run x0 (enc b) = b := fun b ↦ by
      rw [hp]
      funext i
      cases hb : b i <;> simp [directSum_apply, enc, phiZero_val, hb]
    have hinj : Function.Injective (fun b : Fin l → Bool ↦ p.leaf x0 (enc b)) := by
      intro b₁ b₂ h
      have h1 := congrArg p.leafOutput h
      rw [← Protocol.run_eq_leafOutput_leaf, ← Protocol.run_eq_leafOutput_leaf, hval, hval] at h1
      exact h1
    have hle : 2 ^ l ≤ p.leafCount := by
      have := Fintype.card_le_of_injective _ hinj
      simpa using this
    have hpow : 2 ^ l ≤ 2 ^ p.depth := hle.trans p.leafCount_le_two_pow_depth
    exact_mod_cast (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

/-- Key numerical inequality `178 * log₂(255 / 256) ≤ -1` (equivalently `255^178 ≤ 2^1423`). -/
private theorem ceil_178_logb_paramQ_le (h : ℕ) :
    ⌈((178 * h : ℕ) : ℝ) * Real.logb 2 (paramQ : ℝ)⌉₊ ≤ 178 * paramK * h - h := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < (178 : ℝ) / 256 := by
    have h1 := Real.log_two_lt_d9
    linarith
  have hlog255 : Real.log ((255 : ℝ) / 256) ≤ -(1 : ℝ) / 256 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 255 / 256)
    linarith
  have hlogb_neg : 178 * Real.logb 2 ((255 : ℝ) / 256) ≤ -1 := by
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
    nlinarith
  have hQ_cast : (paramQ : ℝ) = (2 : ℝ) ^ paramK * ((255 : ℝ) / 256) := by
    rw [paramQ_cast]; ring
  have hlogQ : Real.logb 2 (paramQ : ℝ) = (paramK : ℝ) + Real.logb 2 ((255 : ℝ) / 256) := by
    rw [hQ_cast, Real.logb_mul (by positivity) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  apply Nat.ceil_le.mpr
  rw [hlogQ]
  have hle_sub : h ≤ 178 * paramK * h := by rw [paramK_eq]; nlinarith
  rw [Nat.cast_sub hle_sub]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) h]

/-- Corollary `cor:upper-bound-phi` (`main.tex:4095-4127`):
for `k = 10000`, `i ≥ 0`, and `h ≥ 0`, we have
`D(φ_i^{178 h}) ≤ 178 h + i (178 k h - h)`. -/
theorem phiSeq_directSum_upper_bound (i h : ℕ) :
    funCommComplexity (directSum (178 * h) (phiSeq i).val) ≤
      178 * h + i * (178 * paramK * h - h) := by
  induction i with
  | zero =>
    rw [phiSeq_zero, funCommComplexity_directSum_phiZero]
    omega
  | succ i ih =>
    have hstep : funCommComplexity (directSum (178 * h) (phiSeq (i + 1)).val) ≤
        funCommComplexity (directSum (178 * h) (phiSeq i).val) +
          ⌈((178 * h : ℕ) : ℝ) * Real.logb 2 (paramQ : ℝ)⌉₊ := by
      have h1 : phiSeq (i + 1) = ((phiSeq i).interlace paramQ).transpose := rfl
      rw [h1, funCommComplexity_directSum_transpose]
      exact funCommComplexity_directSum_interlace_le (phiSeq i) (l := 178 * h) paramQ_pos
    have hnum := ceil_178_logb_paramQ_le h
    have hcalc : 178 * h + i * (178 * paramK * h - h) + (178 * paramK * h - h) =
        178 * h + (i + 1) * (178 * paramK * h - h) := by ring
    omega

/-- Helper: `funCommComplexity g.val` equals `g.commComplexity`. -/
private theorem funCommComplexity_val_eq (g : BoolGame) :
    funCommComplexity g.val = g.commComplexity := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hd⟩ := g.exists_optimal_protocol
    rw [← ENat.natCast_le_natCast, coe_funCommComplexity_bool]
    exact (Protocol.ecomplexityFun_le_depth hp).trans (by exact_mod_cast hd.le)
  · rw [BoolGame.commComplexity_le_iff]
    exact Protocol.ecomplexityFun_le_iff.mp (coe_funCommComplexity_bool g.val).ge

/-- Helper: duplicating rows and columns along surjections preserves both single-instance and
direct-sum deterministic communication complexity. -/
private theorem funCommComplexity_comp_surjective {X Y X' Y' : Type*} [Finite X] [Finite Y]
    [Finite X'] [Finite Y'] (f : X → Y → Bool) (σ : X' → X) (τ : Y' → Y)
    (hσ : Function.Surjective σ) (hτ : Function.Surjective τ) :
    funCommComplexity (fun x y ↦ f (σ x) (τ y)) = funCommComplexity f ∧
    ∀ l : ℕ, funCommComplexity (directSum l (fun x y ↦ f (σ x) (τ y))) =
      funCommComplexity (directSum l f) := by
  choose σInv hσInv using hσ
  choose τInv hτInv using hτ
  constructor
  · rw [← ENat.natCast_inj, coe_funCommComplexity_bool, coe_funCommComplexity_bool]
    refine le_antisymm (Protocol.ecomplexityFun_comap_le f σ τ) ?_
    have hf : f = fun x y ↦ (fun x' y' ↦ f (σ x') (τ y')) (σInv x) (τInv y) := by
      funext x y; dsimp only; rw [hσInv, hτInv]
    conv_lhs => rw [hf]
    exact Protocol.ecomplexityFun_comap_le (fun x' y' ↦ f (σ x') (τ y')) σInv τInv
  · intro l
    rw [← ENat.natCast_inj, coe_funCommComplexity_directSum, coe_funCommComplexity_directSum]
    refine le_antisymm ?_ ?_
    · have h1 : directSum l (fun x y ↦ f (σ x) (τ y)) = fun x y ↦
          directSum l f (fun i ↦ σ (x i)) (fun i ↦ τ (y i)) := rfl
      rw [h1]
      exact Protocol.ecomplexityFun_comap_le _ _ _
    · have h2 : directSum l f = fun x y ↦
          directSum l (fun x' y' ↦ f (σ x') (τ y'))
            (fun i ↦ σInv (x i)) (fun i ↦ τInv (y i)) := by
        funext x y i; simp [directSum_apply, hσInv, hτInv]
      conv_lhs => rw [h2]
      exact Protocol.ecomplexityFun_comap_le _ _ _

/-- Existence of a surjection `BitString n → Fin m` whenever `1 ≤ m ≤ 2 ^ n`. -/
private theorem exists_surj_bitString {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ n) :
    ∃ σ : BitString n → Fin m, Function.Surjective σ := by
  let e : BitString n ≃ Fin (2 ^ n) :=
    (Fintype.equivFinOfCardEq (by simp)).trans (finCongr rfl)
  refine ⟨fun x ↦ if h : (e x).val < m then ⟨(e x).val, h⟩ else ⟨0, hm1⟩, fun y ↦ ?_⟩
  refine ⟨e.symm ⟨y.val, lt_of_lt_of_le y.isLt hm2⟩, ?_⟩
  simp [y.isLt]

/-- Theorem `th:main` (`main.tex:318-329` & `4130-4208`):
there exists a family `f_n : {0,1}^n × {0,1}^n → {0,1}` of total Boolean functions such that
for all `N, L, C ∈ ℕ`, there exist `n ≥ N` and `l ≥ L` (`l ≥ 1`) satisfying
`D(f_n) > D(f_n^l) / l + C`. -/
theorem exists_directSum_refutation :
    ∃ f : ∀ n : ℕ, BitString n → BitString n → Bool,
      ∀ N L C : ℕ, ∃ n ≥ N, ∃ l ≥ L, 1 ≤ l ∧
        (funCommComplexity (directSum l (f n)) : ℝ) / (l : ℝ) + (C : ℝ) <
          (funCommComplexity (f n) : ℝ) := by
  classical
  have hQ2 : 2 ≤ paramQ := by
    change 2 ≤ 255 * 2 ^ (paramK - 8)
    exact le_trans (by norm_num) (Nat.mul_le_mul_left 255 (Nat.one_le_pow _ 2 (by norm_num)))
  -- For each n ≥ 1, let i_n be the largest i with (phiSeq i).rows ≤ 2^n and (phiSeq i).cols ≤ 2^n
  have hex_max : ∀ n : ℕ, 1 ≤ n → ∃ i : ℕ,
      (phiSeq i).rows ≤ 2 ^ n ∧ (phiSeq i).cols ≤ 2 ^ n ∧
      ∀ j : ℕ, (phiSeq j).rows ≤ 2 ^ n → (phiSeq j).cols ≤ 2 ^ n → j ≤ i := by
    intro n hn
    obtain ⟨M, hMr, hMc⟩ := altGame_dims_unbounded hQ2 (2 ^ n)
    have h0 : (phiSeq 0).rows ≤ 2 ^ n ∧ (phiSeq 0).cols ≤ 2 ^ n := by
      have h2n : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      rw [phiSeq_zero, phiZero_rows, phiZero_cols]
      omega
    set S : Finset ℕ :=
      (Finset.range (M + 1)).filter fun i ↦ (phiSeq i).rows ≤ 2 ^ n ∧ (phiSeq i).cols ≤ 2 ^ n
    have hSne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), h0⟩⟩
    obtain ⟨i_max, hi_mem, hi_max⟩ := Finset.exists_max_image S id hSne
    refine ⟨i_max, (mem_filter.mp hi_mem).2.1, (mem_filter.mp hi_mem).2.2, fun j hjr hjc ↦ ?_⟩
    have hj_lt : j < M + 1 := by
      by_contra hge
      push Not at hge
      have hmono := altGame_dims_mono hQ2 (by omega : M ≤ j)
      have : 2 ^ n < (phiSeq j).rows := lt_of_lt_of_le hMr hmono.1
      omega
    exact hi_max j (mem_filter.mpr ⟨mem_range.mpr hj_lt, hjr, hjc⟩)
  -- Construct f_n by duplicating rows and columns of phiSeq (i_n) for n ≥ 1 (and false for n = 0)
  have hex_fn : ∀ n : ℕ, ∃ fn : BitString n → BitString n → Bool,
      ∀ hn : 1 ≤ n,
        let i_n := (hex_max n hn).choose
        funCommComplexity fn = (phiSeq i_n).commComplexity ∧
        ∀ l : ℕ, funCommComplexity (directSum l fn) =
          funCommComplexity (directSum l (phiSeq i_n).val) := by
    intro n
    by_cases hn : 1 ≤ n
    · set i_n := (hex_max n hn).choose
      have hspec := (hex_max n hn).choose_spec
      have hpos := altGame_dims_pos paramQ_pos i_n
      obtain ⟨σ, hσ⟩ := exists_surj_bitString hpos.1 hspec.1
      obtain ⟨τ, hτ⟩ := exists_surj_bitString hpos.2 hspec.2.1
      refine ⟨fun u v ↦ (phiSeq i_n).val (σ u) (τ v), fun _ ↦ ?_⟩
      have hcomp := funCommComplexity_comp_surjective (phiSeq i_n).val σ τ hσ hτ
      exact ⟨hcomp.1.trans (funCommComplexity_val_eq (phiSeq i_n)), hcomp.2⟩
    · exact ⟨fun _ _ ↦ false, fun h ↦ (hn h).elim⟩
  choose f hf using hex_fn
  refine ⟨f, fun N L C ↦ ?_⟩
  set i₀ : ℕ := 178 * (C + 2)
  set l : ℕ := 178 * (L + 1)
  set n : ℕ := max N (max 1 (max (Nat.clog 2 (phiSeq i₀).rows) (Nat.clog 2 (phiSeq i₀).cols)))
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnN : N ≤ n := le_max_left _ _
  have hlL : L ≤ l := by dsimp [l]; omega
  have hl1 : 1 ≤ l := by dsimp [l]; omega
  refine ⟨n, hnN, l, hlL, hl1, ?_⟩
  set i_n := (hex_max n hn1).choose
  have hspec := (hex_max n hn1).choose_spec
  have hr_le : (phiSeq i₀).rows ≤ 2 ^ n := by
    refine (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hc_le : (phiSeq i₀).cols ≤ 2 ^ n := by
    refine (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hin_ge : i₀ ≤ i_n := hspec.2.2 i₀ hr_le hc_le
  have hin_pos : 1 ≤ i_n := by dsimp [i₀] at hin_ge; omega
  obtain ⟨hsingle, hds⟩ := hf n hn1
  rw [hsingle, hds l]
  have hlb := phiSeq_commComplexity_lower_bound hin_pos
  have hub := phiSeq_directSum_upper_bound i_n (L + 1)
  have hlbR : (paramK : ℝ) * (i_n : ℝ) ≤ ((phiSeq i_n).commComplexity : ℝ) := by
    exact_mod_cast hlb
  have hubR : (funCommComplexity (directSum (178 * (L + 1)) (phiSeq i_n).val) : ℝ) ≤
      178 * ((L + 1 : ℕ) : ℝ) + (i_n : ℝ) * (178 * (paramK : ℝ) * ((L + 1 : ℕ) : ℝ) -
        ((L + 1 : ℕ) : ℝ)) := by
    have hle_sub : L + 1 ≤ 178 * paramK * (L + 1) :=
      Nat.le_mul_of_pos_left (L + 1) (by rw [paramK_eq]; norm_num)
    have hcast : ((178 * (L + 1) + i_n * (178 * paramK * (L + 1) - (L + 1)) : ℕ) : ℝ) =
        178 * ((L + 1 : ℕ) : ℝ) + (i_n : ℝ) * (178 * (paramK : ℝ) * ((L + 1 : ℕ) : ℝ) -
          ((L + 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle_sub]
      push_cast; ring
    rw [← hcast]
    exact_mod_cast hub
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  have hl_eq : (l : ℝ) = 178 * ((L + 1 : ℕ) : ℝ) := by dsimp [l]; push_cast; ring
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hl_pos]
  have hC_lt : (178 : ℝ) * ((C : ℝ) + 1) < (i_n : ℝ) := by
    have : 178 * (C + 2) ≤ i_n := hin_ge
    have hR : (178 : ℝ) * ((C : ℝ) + 2) ≤ (i_n : ℝ) := by exact_mod_cast this
    linarith
  have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  dsimp [l] at hubR ⊢
  nlinarith only [hlbR, hubR, hC_lt, hL1_pos, hl_eq]

/-- Explicit refutation of the Direct Sum Conjecture (Conjecture 2.6, `main.tex:301-311`). -/
theorem not_directSumConjecture : ¬ DirectSumConjecture := by
  intro hconj
  obtain ⟨f, hf⟩ := exists_directSum_refutation
  obtain ⟨N, L, C, hNLC⟩ := hconj f
  obtain ⟨n, hn, l, hl, hl1, hgap⟩ := hf N L C
  have hbound := hNLC n hn l hl
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  have hmul : (funCommComplexity (directSum l (f n)) : ℝ) <
      ((funCommComplexity (f n) : ℝ) - (C : ℝ)) * (l : ℝ) :=
    (div_lt_iff₀ hl_pos).mp (lt_sub_iff_add_lt.mpr hgap)
  linarith

/-- Theorem `theorem:multForm` (`main.tex:4212-4235`):
for all `i ≥ 0`, `D(φ_i^{178}) ≤ 178 D(φ_i) + 177`. -/
theorem phiSeq_directSum_178_le (i : ℕ) :
    funCommComplexity (directSum 178 (phiSeq i).val) ≤
      178 * (phiSeq i).commComplexity + 177 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have h0 : funCommComplexity (directSum 178 (phiSeq 0).val) = 178 :=
      funCommComplexity_directSum_phiZero 178
    have hphi0 : 1 ≤ (phiSeq 0).commComplexity := by
      have hne : (phiSeq 0).val ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
          (phiSeq 0).val ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
      rw [BoolGame.le_commComplexity_iff]
      intro p hp
      cases p with
      | output z =>
        have h00 := congrFun (congrFun hp ⟨0, by decide⟩) ⟨0, by decide⟩
        have h01 := congrFun (congrFun hp ⟨0, by decide⟩) ⟨1, by decide⟩
        exact absurd (h00.symm.trans h01) hne
      | alice _ _ _ => simp
      | bob _ _ _ => simp
    omega
  · have hub := phiSeq_directSum_upper_bound i 1
    change funCommComplexity (directSum 178 (phiSeq i).val) ≤ _ at hub
    have hlb := phiSeq_commComplexity_lower_bound hi
    rw [paramK_eq] at hub hlb
    omega

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness showing `PartialProtocol` is inhabited on a non-degenerate domain
(`Fin 2 × Fin 2` with a nontrivial 1-bit protocol). -/
theorem partialProtocol_nonempty_witness :
    ∃ p : PartialProtocol (Fin 2) (Fin 2), p.tree.depth = 1 ∧ p.tree.leafCount = 2 := by
  let t : Protocol (Fin 2) (Fin 2) (Set (Fin 2) × Set (Fin 2)) :=
    Protocol.alice (fun x ↦ x.val == 0)
      (Protocol.output ({⟨0, by decide⟩}, {⟨0, by decide⟩}))
      (Protocol.output ({⟨1, by decide⟩}, {⟨1, by decide⟩}))
  have h0 : t.leafOutput ⟨0, by decide⟩ = ({⟨0, by decide⟩}, {⟨0, by decide⟩}) :=
    Protocol.leafOutput_alice_castAdd _ _ _ ⟨0, by decide⟩
  have h1 : t.leafOutput ⟨1, by decide⟩ = ({⟨1, by decide⟩}, {⟨1, by decide⟩}) :=
    Protocol.leafOutput_alice_natAdd _ _ _ ⟨0, by decide⟩
  refine ⟨⟨t, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    match x with
    | ⟨0, _⟩ => exact ⟨⟨0, by decide⟩, by rw [h0]; rfl⟩
    | ⟨1, _⟩ => exact ⟨⟨1, by decide⟩, by rw [h1]; rfl⟩
  · ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    match y with
    | ⟨0, _⟩ => exact ⟨⟨0, by decide⟩, by rw [h0]; rfl⟩
    | ⟨1, _⟩ => exact ⟨⟨1, by decide⟩, by rw [h1]; rfl⟩
  · intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (hij rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩ => rw [h0, h1]; exact Set.disjoint_singleton.mpr (by decide)
    | ⟨1, _⟩, ⟨0, _⟩ => rw [h1, h0]; exact Set.disjoint_singleton.mpr (by decide)
    | ⟨1, _⟩, ⟨1, _⟩ => exact (hij rfl).elim
  · intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (hij rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩ => rw [h0, h1]; exact Set.disjoint_singleton.mpr (by decide)
    | ⟨1, _⟩, ⟨0, _⟩ => rw [h1, h0]; exact Set.disjoint_singleton.mpr (by decide)
    | ⟨1, _⟩, ⟨1, _⟩ => exact (hij rfl).elim

/-- Joint non-vacuity witness for the hypotheses of `induction_step_general`
(Theorem `thm:induction-k`) on the non-degenerate intended-domain game `φ₁` (`k = 10000`,
`a = 10`). -/
theorem induction_step_general_nonvacuous :
    let a : ℝ := (paramA : ℝ)
    let k : ℕ := paramK
    (3 : ℝ) / 8 < a ∧ 5 ≤ k ∧
    Real.sqrt ((k : ℝ) + a) - 1 ≤ ((k : ℝ) + a) ^ ((1 : ℝ) / 2 - 1 / ((k : ℝ) - 3)) ∧
    1 ≤ bracketComplexity (phiSeq 1) 1 ((2 : ℝ) ^ (-(k : ℝ) - a)) ((2 : ℝ) ^ (-3 : ℝ)) := by
  refine ⟨by rw [paramA_eq]; norm_num, by rw [paramK_eq]; omega, ?_, ?_⟩
  · have hnum := (shifted_rung_arithmetic (j := 0) (by omega)).1
    set ρ : ℝ := Real.sqrt ((paramK : ℝ) + (paramA : ℝ))
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by rw [paramK_eq, paramA_eq]; norm_num)
    have hρ_sq : ρ ^ 2 = (paramK : ℝ) + (paramA : ℝ) :=
      Real.sq_sqrt (by rw [paramK_eq, paramA_eq]; norm_num)
    have hρ_gt1 : 1 < ρ := by
      dsimp [ρ]; rw [paramK_eq, paramA_eq, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpow := Real.rpow_le_rpow (pow_nonneg (by linarith) _)
      (by simpa [Nat.sub_zero] using hnum : (ρ - 1) ^ (paramK - 3) ≤ ρ ^ (paramK - 5))
      (by rw [paramK_eq]; norm_num : (0 : ℝ) ≤ 1 / ((paramK : ℝ) - 3))
    rw [← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith : 0 ≤ ρ - 1),
      ← Real.rpow_mul hρ_pos.le] at hpow
    have hlhs : ((paramK - 3 : ℕ) : ℝ) * (1 / ((paramK : ℝ) - 3)) = 1 := by
      rw [paramK_eq]; norm_num
    rw [hlhs, Real.rpow_one] at hpow
    refine hpow.trans_eq ?_
    rw [← hρ_sq, ← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    congr 1
    rw [paramK_eq]; norm_num
  · have hx0 : (2 : ℝ) ^ (-(paramK : ℝ) - (paramA : ℝ)) =
        (2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ)) := by
      push_cast; congr 1; ring
    rw [hx0]
    exact phiSeq_one_weak_side

end Papers.arxiv_2411_19003

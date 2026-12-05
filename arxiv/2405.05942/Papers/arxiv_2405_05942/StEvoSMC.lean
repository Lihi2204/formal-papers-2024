module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A Pavan, "Improved
   Evolutionary Algorithms for Submodular Maximization with Cost Constraints", arXiv:2405.05942,
   https://arxiv.org/abs/2405.05942, DOI: https://doi.org/10.24963/ijcai.2024/783. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05942.EvoSMC
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Evolutionary Algorithm `st-evo-SMC` and Theorem 2 (Section 4)

This module formalizes Section 4 (`sec:bpo`) of `arXiv:2405.05942` (`main.tex:1018-1090`),
modeling both literal Algorithm 2 (`alg:bpo`) and the sharply repaired Algorithm 2 (`ℓ₀ = 0`,
output over `[0, n]`, ceiling-respecting iteration threshold, and union-bound accounting):

## Main definitions

* `Papers.arxiv_2405_05942.stEvoBlockLen`: block size `H = ⌈e n log(1 / δ)⌉` (`main.tex:1028`).
* `Papers.arxiv_2405_05942.StEvoPool`, `Papers.arxiv_2405_05942.StEvoStepRand`,
  `Papers.arxiv_2405_05942.stEvoStepPMF`, `Papers.arxiv_2405_05942.stEvoStep`,
  `Papers.arxiv_2405_05942.stEvoRunPrefix`: exact discrete-probability formalization of
  Algorithm 2 (`alg:bpo`).
* `Papers.arxiv_2405_05942.stEvoSMCLiteral`: literal Algorithm 2 (`ℓ₀ = 1`, `augAfterUpdate =
  false`, output over `[0, n - 1]`).
* `Papers.arxiv_2405_05942.stEvoSMCWithH`: repaired Algorithm 2 (`ℓ₀ = 0`, output over `[0, n]`)
  parameterized by block length `H`.

## Main results

* `Papers.arxiv_2405_05942.claim2_repaired`: repaired Claim 2 (`claim:Ft`),
  `Pr[F_t ∩ E_t] ≥ (1 - δ) * Pr[E_t]` (hence `Pr[F_t | E_t] ≥ 1 - δ` whenever `Pr[E_t] > 0`) for
  `ℓ₀ = 0` and `H ≥ e n log(1 / δ)`.
* `Papers.arxiv_2405_05942.lemma6_repaired`,
  `Papers.arxiv_2405_05942.lemma6_repaired_of_ge_two`: repaired Lemma 6 (`main.tex:1085-1089`)
  under the ceiling-respecting threshold `T ≥ max(2 H K_β / p, 8 log(1 / δ) / p)`.
* `Papers.arxiv_2405_05942.lemma5_repaired`: repaired Lemma 5 (`lem:Xt-bpo`) with explicit WLOG
  disjunction and union-bound failure probability `K_β * δ`.
* `Papers.arxiv_2405_05942.stEvoSMC_half_approx_unionBound` and
  `Papers.arxiv_2405_05942.stEvoSMC_half_approx_rescaled`: repaired **Theorem 2** (`th:bpo`),
  achieving `1/2`-approximation with probability `≥ 1 - (K_β + 1) ε` under the paper's exact
  `H = ⌈e n log(1 / ε)⌉` and probability `≥ 1 - ε` under the union-bound-adjusted
  `H = ⌈e n log((K_β + 1) / ε)⌉`.
-/

public section

namespace Papers.arxiv_2405_05942

open scoped unitInterval

/-! ## Algorithm 2 (`st-evo-SMC`, `alg:bpo`) Definitions -/

/-- Block length `H = ⌈e n log(1 / δ)⌉` used by `st-evo-SMC` (Algorithm 2 line 2,
`main.tex:1028`). -/
noncomputable def stEvoBlockLen (n : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (Real.exp 1 * (n : ℝ) * Real.log (1 / δ))

/-- Ceiling characterization of `stEvoBlockLen`. -/
theorem stEvoBlockLen_eq_ceil (n : ℕ) (δ : ℝ) :
    stEvoBlockLen n δ = Nat.ceil (Real.exp 1 * (n : ℝ) * Real.log (1 / δ)) := by
  rfl

/-- State of `st-evo-SMC` (Algorithm 2, `alg:bpo`, `main.tex:1022-1054`). -/
@[ext]
structure StEvoPool (V : Type*) [Fintype V] where
  /-- Cardinality-indexed candidate pools `F`, `G`, `G'`. -/
  pool : EvoPool V
  /-- Phase counter `ω`. -/
  ω : ℕ
  /-- Biased-selection counter `ℓ`. -/
  ℓ : ℕ

/-- Initial state of `st-evo-SMC` with initial counter `ℓ₀` (`ℓ₀ = 1` in literal Algorithm 2
line 1028; `ℓ₀ = 0` in the repaired algorithm). -/
def StEvoPool.init {V : Type*} [Fintype V] (ℓ₀ : ℕ) : StEvoPool V where
  pool := EvoPool.empty
  ω := 0
  ℓ := ℓ₀

/-- Per-iteration randomness of `st-evo-SMC`: a biased coin flip `Flip-Coin(p)` paired with an
independent `EvoStepRand V` draw (`Random` slot + `Mutate` mask). -/
abbrev StEvoStepRand (V : Type*) [Fintype V] := Bool × EvoStepRand V

/-- Per-iteration sampling distribution of Algorithm 2 (`alg:bpo`, lines 4–10,
`main.tex:1030-1038`). -/
noncomputable def stEvoStepPMF (V : Type*) [Fintype V] (hn : 0 < Fintype.card V) (p : I) :
    PMF (StEvoStepRand V) :=
  (Cslib.Probability.PMF.coin p).bind fun c ↦
    (evoStepPMF V hn).map fun r ↦ (c, r)

/-- Exact point mass of `stEvoStepPMF`. -/
theorem stEvoStepPMF_apply {V : Type*} [Fintype V] (hn : 0 < Fintype.card V) (p : I)
    (r : StEvoStepRand V) :
    stEvoStepPMF V hn p r = Cslib.Probability.PMF.coin p r.1 * evoStepPMF V hn r.2 := by
  unfold stEvoStepPMF
  exact Cslib.Probability.PMF.bind_map_prodMk_apply _ _ r

/-- First marginal of `stEvoStepPMF` is `coin p`. -/
theorem stEvoStepPMF_map_fst {V : Type*} [Fintype V] (hn : 0 < Fintype.card V) (p : I) :
    (stEvoStepPMF V hn p).map Prod.fst = Cslib.Probability.PMF.coin p := by
  unfold stEvoStepPMF
  exact Cslib.Probability.PMF.map_fst_bind_pair _ _

/-- Flip-mask marginal of `stEvoStepPMF` is `flipMaskPMF`. -/
theorem stEvoStepPMF_map_mask {V : Type*} [Fintype V] (hn : 0 < Fintype.card V) (p : I) :
    (stEvoStepPMF V hn p).map (fun a ↦ a.2.2) = flipMaskPMF V hn := by
  unfold stEvoStepPMF
  have h1 : ((Cslib.Probability.PMF.coin p).bind fun c ↦
      (evoStepPMF V hn).map fun r ↦ (c, r)).map (fun a ↦ a.2.2) =
      (evoStepPMF V hn).map Prod.snd := by
    ext m
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  rw [h1]
  have h2 : (evoStepPMF V hn).map Prod.snd = flipMaskPMF V hn := by
    classical
    ext m
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    dsimp only
    trans (∑ _sel : Bool × Fin (Fintype.card V),
      (2 * Fintype.card V : ENNReal)⁻¹ * flipMaskPMF V hn m)
    · refine Finset.sum_congr rfl fun sel _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp [evoStepPMF_apply]
      · intro m' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hne0 : (2 * Fintype.card V : ENNReal) ≠ 0 := by positivity
    have hneTop : (2 * Fintype.card V : ENNReal) ≠ ⊤ := by finiteness
    have hcast : ((2 * Fintype.card V : ℕ) : ENNReal) = (2 * Fintype.card V : ENNReal) := by
      push_cast; rfl
    rw [hcast, ENNReal.mul_inv_cancel hne0 hneTop, one_mul]
  exact h2

/-- Coin-preserving equivalence on `StEvoStepRand V` permuting only the mutation flip mask by
`π : Equiv.Perm V`. -/
def stEvoMaskEquiv {V : Type*} [Fintype V] (π : Equiv.Perm V) :
    StEvoStepRand V ≃ StEvoStepRand V :=
  Equiv.prodCongr (Equiv.refl Bool)
    (Equiv.prodCongr (Equiv.refl (Bool × Fin (Fintype.card V))) (maskPermEquiv π))

/-- `stEvoMaskEquiv` preserves `stEvoStepPMF` pointwise. -/
theorem stEvoStepPMF_stEvoMaskEquiv {V : Type*} [Fintype V] (hn : 0 < Fintype.card V) (p : I)
    (π : Equiv.Perm V) (r : StEvoStepRand V) :
    stEvoStepPMF V hn p (stEvoMaskEquiv π r) = stEvoStepPMF V hn p r := by
  rw [stEvoStepPMF_apply, stEvoStepPMF_apply]
  congr 1
  rw [evoStepPMF_apply, evoStepPMF_apply]
  congr 1
  exact flipMaskPMF_maskPermEquiv hn π r.2.2

/-- One deterministic iteration of Algorithm 2 (`alg:bpo`, lines 4–17, `main.tex:1030-1050`). -/
noncomputable def stEvoStep {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (H : ℕ)
    (st : StEvoPool V) (r : StEvoStepRand V) : StEvoPool V :=
  let S := if r.1 then
    if hω : st.ω < Fintype.card V + 1 then st.pool.G ⟨st.ω, hω⟩ else ∅
    else st.pool.select r.2.1
  let ℓ' := if r.1 then st.ℓ + 1 else st.ℓ
  let ω' := if r.1 ∧ 0 < H ∧ ℓ' % H = 0 then st.ω + 1 else st.ω
  let S' := applyFlip S r.2.2
  ⟨evoUpdate inst augAfterUpdate st.pool S', ω', ℓ'⟩

/-- Running Algorithm 2 for `t` iterations on a randomness tape `r : Fin t → StEvoStepRand V`. -/
noncomputable def stEvoRunPrefix {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (ℓ₀ H : ℕ) :
    (t : ℕ) → (Fin t → StEvoStepRand V) → StEvoPool V
  | 0, _ => StEvoPool.init ℓ₀
  | t + 1, r =>
      stEvoStep inst augAfterUpdate H
        (stEvoRunPrefix inst augAfterUpdate ℓ₀ H t (fun i ↦ r i.castSucc)) (r (Fin.last t))

/-- Output distribution of **literal Algorithm 2 (`st-evo-SMC`)** (`alg:bpo`, `main.tex:1022-1054`):
`ℓ₀ = 1`, `H = ⌈e n log(1 / ε)⌉`, `augAfterUpdate = false`, and output over `[0, n - 1]`. -/
noncomputable def stEvoSMCLiteral {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (hn : 0 < Fintype.card V) (p : I) (ε : ℝ) (T : ℕ) :
    PMF (Finset V) :=
  (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)).map
    fun r ↦ (stEvoRunPrefix inst false 1 (stEvoBlockLen (Fintype.card V) ε) T r).pool.outputPrefix
      hn inst

/-- Output distribution of repaired Algorithm 2 (`ℓ₀ = 0`, output over `[0, n]`) with explicit
block length `H` and augmentation order `augAfterUpdate`. -/
noncomputable def stEvoSMCWithH {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (H : ℕ)
    (hn : 0 < Fintype.card V) (p : I) (T : ℕ) : PMF (Finset V) :=
  (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)).map
    fun r ↦ (stEvoRunPrefix inst augAfterUpdate 0 H T r).pool.output inst

/-- Initial state of `stEvoRunPrefix` at step `0`. -/
theorem stEvoRunPrefix_zero {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (ℓ₀ H : ℕ)
    (r : Fin 0 → StEvoStepRand V) :
    stEvoRunPrefix inst augAfterUpdate ℓ₀ H 0 r = StEvoPool.init ℓ₀ := by
  rfl

/-- Pool component after one step of `stEvoRunPrefix`. -/
theorem stEvoRunPrefix_pool_succ {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (ℓ₀ H t : ℕ)
    (r : Fin (t + 1) → StEvoStepRand V) :
    let prev := stEvoRunPrefix inst augAfterUpdate ℓ₀ H t (fun i ↦ r i.castSucc)
    let S := if (r (Fin.last t)).1 then
      if hω : prev.ω < Fintype.card V + 1 then prev.pool.G ⟨prev.ω, hω⟩ else ∅
      else prev.pool.select (r (Fin.last t)).2.1
    (stEvoRunPrefix inst augAfterUpdate ℓ₀ H (t + 1) r).pool =
      evoUpdate inst augAfterUpdate prev.pool (applyFlip S (r (Fin.last t)).2.2) := by
  rfl

/-- `StEvoPool.init ℓ₀` has `pool = EvoPool.empty`, `ω = 0`, and `ℓ = ℓ₀`. -/
theorem stEvoPool_init_fields {V : Type*} [Fintype V] (ℓ₀ : ℕ) :
    (StEvoPool.init (V := V) ℓ₀).pool = EvoPool.empty ∧
      (StEvoPool.init (V := V) ℓ₀).ω = 0 ∧
      (StEvoPool.init (V := V) ℓ₀).ℓ = ℓ₀ :=
  ⟨rfl, rfl, rfl⟩

/-- `stEvoSMCLiteral` as a pushforward of the `T`-fold product `stEvoStepPMF`. -/
theorem stEvoSMCLiteral_eq_map {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (hn : 0 < Fintype.card V) (p : I) (ε : ℝ) (T : ℕ) :
    stEvoSMCLiteral inst hn p ε T =
      (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)).map
        fun r ↦
          (stEvoRunPrefix inst false 1 (stEvoBlockLen (Fintype.card V) ε) T r).pool.outputPrefix
            hn inst := by
  rfl

/-- `stEvoSMCWithH` as a pushforward of the `T`-fold product `stEvoStepPMF`. -/
theorem stEvoSMCWithH_eq_map {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (H : ℕ)
    (hn : 0 < Fintype.card V) (p : I) (T : ℕ) :
    stEvoSMCWithH inst augAfterUpdate H hn p T =
      (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)).map
        fun r ↦ (stEvoRunPrefix inst augAfterUpdate 0 H T r).pool.output inst := by
  rfl

/-- Every state produced by `stEvoRunPrefix` has a valid candidate pool. -/
theorem stEvoRunPrefix_valid {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (ℓ₀ H : ℕ) :
    ∀ (t : ℕ) (r : Fin t → StEvoStepRand V),
      (stEvoRunPrefix inst augAfterUpdate ℓ₀ H t r).pool.Valid inst
  | 0, _ => EvoPool.valid_empty inst
  | t + 1, r =>
      evoUpdate_valid inst augAfterUpdate
        (stEvoRunPrefix_valid inst augAfterUpdate ℓ₀ H t (fun i ↦ r i.castSucc)) _

/-- Monotonicity of `bestVal` across prefixes of `stEvoRunPrefix`. -/
theorem stEvoRunPrefix_bestVal_mono {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (ℓ₀ H : ℕ) {T : ℕ}
    (r : Fin T → StEvoStepRand V) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ T) :
    (stEvoRunPrefix inst augAfterUpdate ℓ₀ H t₁
        (fun i : Fin t₁ ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 (h12.trans h2T)⟩)).pool.bestVal inst ≤
      (stEvoRunPrefix inst augAfterUpdate ℓ₀ H t₂
        (fun i : Fin t₂ ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 h2T⟩)).pool.bestVal inst := by
  induction t₂ with
  | zero =>
    have ht1 : t₁ = 0 := Nat.le_zero.mp h12
    subst ht1
    exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hm : t₁ ≤ m := Nat.le_of_lt_succ hlt
      exact (ih hm (Nat.le_of_succ_le h2T)).trans
        (bestVal_le_evoUpdate inst augAfterUpdate
          (stEvoRunPrefix_valid inst augAfterUpdate ℓ₀ H m _) _)

/-- Monotonicity of `surrogate (pool.G j)` across prefixes of `stEvoRunPrefix`. -/
theorem stEvoRunPrefix_surrogate_G_mono {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (ℓ₀ H : ℕ) {T : ℕ}
    (r : Fin T → StEvoStepRand V) (j : Fin (Fintype.card V + 1))
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ T) :
    inst.surrogate ((stEvoRunPrefix inst augAfterUpdate ℓ₀ H t₁
        (fun i : Fin t₁ ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 (h12.trans h2T)⟩)).pool.G j) ≤
      inst.surrogate ((stEvoRunPrefix inst augAfterUpdate ℓ₀ H t₂
        (fun i : Fin t₂ ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 h2T⟩)).pool.G j) := by
  induction t₂ with
  | zero =>
    have ht1 : t₁ = 0 := Nat.le_zero.mp h12
    subst ht1
    exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hm : t₁ ≤ m := Nat.le_of_lt_succ hlt
      exact (ih hm (Nat.le_of_succ_le h2T)).trans
        (surrogate_G_le_evoUpdate inst augAfterUpdate _ _ j)

/-! ## Deterministic Coin-Counter and Phase-Index Identities -/

/-- Number of `true` entries (heads flips) in a Boolean sequence `coins : Fin T → Bool`. -/
def coinCount {T : ℕ} (coins : Fin T → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin T ↦ coins i = true).card

/-- Number of heads flips strictly before index `t : Fin T`. -/
def coinCountBefore {T : ℕ} (coins : Fin T → Bool) (t : Fin T) : ℕ :=
  coinCount (prefixOf coins t)

/-- `coinCount` as a real sum of `0`-`1` indicators. -/
theorem coinCount_cast_eq_sum {T : ℕ} (coins : Fin T → Bool) :
    (coinCount coins : ℝ) = ∑ i : Fin T, if coins i then (1 : ℝ) else 0 := by
  unfold coinCount
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- One-step recursion for `coinCount`. -/
theorem coinCount_succ {m : ℕ} (coins : Fin (m + 1) → Bool) :
    coinCount coins =
      coinCount (fun i : Fin m ↦ coins i.castSucc) +
        if coins (Fin.last m) = true then 1 else 0 := by
  unfold coinCount
  have hcast : ∀ s : Finset (Fin (m + 1)),
      (s.card : ℕ) = ∑ i : Fin (m + 1), if i ∈ s then 1 else 0 := fun s ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext x; simp
  have hcast' : ∀ s : Finset (Fin m),
      (s.card : ℕ) = ∑ i : Fin m, if i ∈ s then 1 else 0 := fun s ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext x; simp
  rw [hcast, hcast', Fin.sum_univ_castSucc]
  simp

/-- Closed form for the counter `ℓ` in `stEvoRunPrefix`. -/
theorem stEvoRunPrefix_ℓ_eq {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (ℓ₀ H : ℕ) :
    ∀ (t : ℕ) (r : Fin t → StEvoStepRand V),
      (stEvoRunPrefix inst augAfterUpdate ℓ₀ H t r).ℓ = ℓ₀ + coinCount (fun i ↦ (r i).1)
  | 0, _ => by simp [stEvoRunPrefix, StEvoPool.init, coinCount]
  | m + 1, r => by
    have ih := stEvoRunPrefix_ℓ_eq inst augAfterUpdate ℓ₀ H m (fun i ↦ r i.castSucc)
    have hc := coinCount_succ (fun i : Fin (m + 1) ↦ (r i).1)
    change (if (r (Fin.last m)).1 = true then
        (stEvoRunPrefix inst augAfterUpdate ℓ₀ H m (fun i ↦ r i.castSucc)).ℓ + 1
      else (stEvoRunPrefix inst augAfterUpdate ℓ₀ H m (fun i ↦ r i.castSucc)).ℓ) = _
    rw [ih, hc]
    cases (r (Fin.last m)).1 <;> simp [Nat.add_assoc]

/-- Closed form for `ω` in `stEvoRunPrefix` whenever `ℓ₀ < H`:
`ω(t) = (ℓ₀ + coinCount) / H`. -/
theorem stEvoRunPrefix_ω_eq_div_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) {ℓ₀ H : ℕ} (hH : 0 < H) (hℓ₀ : ℓ₀ < H) :
    ∀ (t : ℕ) (r : Fin t → StEvoStepRand V),
      (stEvoRunPrefix inst augAfterUpdate ℓ₀ H t r).ω = (ℓ₀ + coinCount (fun i ↦ (r i).1)) / H
  | 0, _ => by
    change (0 : ℕ) = (ℓ₀ + coinCount (fun i : Fin 0 ↦ _)) / H
    simp only [coinCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero]
    exact (Nat.div_eq_of_lt hℓ₀).symm
  | m + 1, r => by
    have ih := stEvoRunPrefix_ω_eq_div_of_lt inst augAfterUpdate hH hℓ₀ m (fun i ↦ r i.castSucc)
    have hℓ := stEvoRunPrefix_ℓ_eq inst augAfterUpdate ℓ₀ H m (fun i ↦ r i.castSucc)
    have hc := coinCount_succ (fun i : Fin (m + 1) ↦ (r i).1)
    set L := ℓ₀ + coinCount (fun i : Fin m ↦ (r i.castSucc).1)
    change (if (r (Fin.last m)).1 = true ∧ 0 < H ∧
        (if (r (Fin.last m)).1 = true then
          (stEvoRunPrefix inst augAfterUpdate ℓ₀ H m (fun i ↦ r i.castSucc)).ℓ + 1
        else (stEvoRunPrefix inst augAfterUpdate ℓ₀ H m (fun i ↦ r i.castSucc)).ℓ) % H = 0 then
        (stEvoRunPrefix inst augAfterUpdate ℓ₀ H m (fun i ↦ r i.castSucc)).ω + 1
      else (stEvoRunPrefix inst augAfterUpdate ℓ₀ H m (fun i ↦ r i.castSucc)).ω) = _
    rw [ih, hℓ, hc, ← Nat.add_assoc]
    cases hb : (r (Fin.last m)).1
    · simp [L]
    · simp only [true_and, ↓reduceIte, hH]
      rw [Nat.succ_div]
      by_cases hd : (L + 1) % H = 0
      · rw [ite_eq_left hd, ite_eq_left (Nat.dvd_iff_mod_eq_zero.mpr hd)]
      · rw [ite_eq_right hd, ite_eq_right (mt Nat.dvd_iff_mod_eq_zero.mp hd), add_zero]

/-- Closed form for `ω` in `stEvoRunPrefix` when `ℓ₀ = 0` and `0 < H`:
`ω(t) = coinCount / H`. -/
theorem stEvoRunPrefix_ω_eq_div {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) {H : ℕ} (hH : 0 < H)
    (t : ℕ) (r : Fin t → StEvoStepRand V) :
    (stEvoRunPrefix inst augAfterUpdate 0 H t r).ω = coinCount (fun i ↦ (r i).1) / H := by
  simpa only [zero_add] using stEvoRunPrefix_ω_eq_div_of_lt inst augAfterUpdate hH hH t r

/-- If every coin flip is `true`, then `coinCount coins = T`. -/
theorem coinCount_of_all_true {T : ℕ} {coins : Fin T → Bool} (h : ∀ i : Fin T, coins i = true) :
    coinCount coins = T := by
  unfold coinCount
  have hfilt : (Finset.univ.filter fun i : Fin T ↦ coins i = true) = Finset.univ := by
    ext i; simp [h i]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- `coinCountBefore` is strictly monotone on heads indices: if `s < t` and `coins s = true`,
then `coinCountBefore coins s < coinCountBefore coins t`. -/
private theorem coinCountBefore_lt_of_lt {T : ℕ} (coins : Fin T → Bool) {s t : Fin T}
    (hst : s < t) (hs : coins s = true) :
    coinCountBefore coins s < coinCountBefore coins t := by
  unfold coinCountBefore coinCount
  let emb : Fin s.1 ↪ Fin t.1 :=
    ⟨fun i ↦ ⟨i.1, Nat.lt_trans i.2 hst⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let A : Finset (Fin s.1) := Finset.univ.filter fun i ↦ prefixOf coins s i = true
  let B : Finset (Fin t.1) := Finset.univ.filter fun i ↦ prefixOf coins t i = true
  have hsub : A.map emb ⊂ B := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨⟨s.1, hst⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [prefixOf_apply]; exact hs⟩
      · intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
        have : i.1 = s.1 := congrArg Fin.val hi
        exact absurd this (ne_of_lt i.2)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      have hi' : prefixOf coins s i = true := (Finset.mem_filter.mp hi).2
      rw [prefixOf_apply] at hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [prefixOf_apply]; exact hi'⟩
  simpa only [Finset.card_map] using Finset.card_lt_card hsub

/-- `coinCountBefore coins t < coinCount coins` whenever `coins t = true`. -/
private theorem coinCountBefore_lt_coinCount {T : ℕ} (coins : Fin T → Bool) {t : Fin T}
    (ht : coins t = true) :
    coinCountBefore coins t < coinCount coins := by
  unfold coinCountBefore coinCount
  let emb : Fin t.1 ↪ Fin T :=
    ⟨fun i ↦ ⟨i.1, Nat.lt_trans i.2 t.2⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let A : Finset (Fin t.1) := Finset.univ.filter fun i ↦ prefixOf coins t i = true
  let B : Finset (Fin T) := Finset.univ.filter fun i ↦ coins i = true
  have hsub : A.map emb ⊂ B := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
      have : i.1 = t.1 := congrArg Fin.val hi
      exact absurd this (ne_of_lt i.2)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      have hi' : prefixOf coins t i = true := (Finset.mem_filter.mp hi).2
      rw [prefixOf_apply] at hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
  simpa only [Finset.card_map] using Finset.card_lt_card hsub

/-- `coinCountBefore` maps the set of heads indices bijectively onto `Finset.range (coinCount)`. -/
private theorem image_coinCountBefore_eq_range {T : ℕ} (coins : Fin T → Bool) :
    (Finset.univ.filter fun t : Fin T ↦ coins t = true).image (coinCountBefore coins) =
      Finset.range (coinCount coins) := by
  let S := Finset.univ.filter fun t : Fin T ↦ coins t = true
  have hinj : Set.InjOn (coinCountBefore coins) (S : Set (Fin T)) := by
    intro s hs t ht hEq
    have hs' : coins s = true := (Finset.mem_filter.mp hs).2
    have ht' : coins t = true := (Finset.mem_filter.mp ht).2
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact absurd hEq (ne_of_lt (coinCountBefore_lt_of_lt coins hlt hs'))
    · rfl
    · exact absurd hEq.symm (ne_of_lt (coinCountBefore_lt_of_lt coins hgt ht'))
  have hsub : S.image (coinCountBefore coins) ⊆ Finset.range (coinCount coins) := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (coinCountBefore_lt_coinCount coins (Finset.mem_filter.mp ht).2)
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]; rfl)

/-- The set of heads iterations belonging to phase `k` (i.e., `ω = k` at the start of iteration
`t` under `ℓ₀ = 0`). -/
def phaseIndices {T : ℕ} (coins : Fin T → Bool) (H k : ℕ) : Finset (Fin T) :=
  Finset.univ.filter fun t : Fin T ↦ coins t = true ∧ coinCountBefore coins t / H = k

/-- Whenever `0 < H` and `(k + 1) * H ≤ coinCount coins`, phase `k` contains exactly `H` heads
iterations. -/
theorem card_phaseIndices_eq {T : ℕ} (coins : Fin T → Bool) {H k : ℕ} (hH : 0 < H)
    (hcount : (k + 1) * H ≤ coinCount coins) :
    (phaseIndices coins H k).card = H := by
  let P := phaseIndices coins H k
  have hinj : Set.InjOn (coinCountBefore coins) (P : Set (Fin T)) := by
    intro s hs t ht hEq
    have hs' : coins s = true := (Finset.mem_filter.mp hs).2.1
    have ht' : coins t = true := (Finset.mem_filter.mp ht).2.1
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact absurd hEq (ne_of_lt (coinCountBefore_lt_of_lt coins hlt hs'))
    · rfl
    · exact absurd hEq.symm (ne_of_lt (coinCountBefore_lt_of_lt coins hgt ht'))
  have himg : P.image (coinCountBefore coins) = Finset.Ico (k * H) ((k + 1) * H) := by
    ext m
    rw [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hdiv : coinCountBefore coins t / H = k := (Finset.mem_filter.mp ht).2.2
      have h1 : k * H ≤ coinCountBefore coins t := by
        rw [← hdiv, mul_comm]; exact Nat.mul_div_le _ _
      have h2 : coinCountBefore coins t < (k + 1) * H := by
        have hlt := Nat.lt_div_mul_add (a := coinCountBefore coins t) hH
        rw [hdiv] at hlt
        linarith
      exact ⟨h1, h2⟩
    · rintro ⟨hm1, hm2⟩
      have hmrange : m ∈ Finset.range (coinCount coins) :=
        Finset.mem_range.mpr (lt_of_lt_of_le hm2 hcount)
      rw [← image_coinCountBefore_eq_range coins] at hmrange
      obtain ⟨t, ht, htm⟩ := Finset.mem_image.mp hmrange
      have hdiv : m / H = k := by
        have hle : k ≤ m / H := (Nat.le_div_iff_mul_le hH).mpr hm1
        have hlt : m / H < k + 1 := (Nat.div_lt_iff_lt_mul hH).mpr hm2
        omega
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2,
        htm.symm ▸ hdiv⟩, htm⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Ico]
  rw [add_mul, one_mul, Nat.add_sub_cancel_left]

/-- Every index `s ∈ phaseIndices coins H k` precedes or equals `t` when `t` is the final heads
index of phase `k` (`coins t = true`, `(coinCountBefore coins t + 1) % H = 0`,
`coinCountBefore coins t / H = k`). -/
theorem le_of_mem_phaseIndices_of_end {T : ℕ} (coins : Fin T → Bool) {H : ℕ}
    {t s : Fin T} (ht : coins t = true) (hend : (coinCountBefore coins t + 1) % H = 0)
    (hs : s ∈ phaseIndices coins H (coinCountBefore coins t / H)) :
    s ≤ t := by
  by_contra hlt
  push Not at hlt
  have hts_lt := coinCountBefore_lt_of_lt coins hlt ht
  have hsdiv : coinCountBefore coins s / H = coinCountBefore coins t / H :=
    (Finset.mem_filter.mp hs).2.2
  have hge : coinCountBefore coins t + 1 ≤ coinCountBefore coins s := hts_lt
  have hdiv_ge : coinCountBefore coins t / H + 1 ≤ coinCountBefore coins s / H := by
    have h1 : (coinCountBefore coins t + 1) / H = coinCountBefore coins t / H + 1 := by
      rw [Nat.succ_div, ite_eq_left (Nat.dvd_iff_mod_eq_zero.mpr hend)]
    rw [← h1]
    exact Nat.div_le_div_right hge
  omega

/-! ## Master Decoupling Lemma (`stEvo_conditional_miss_le`) -/

/-- Exact product probability over `Fin T → EvoStepRand V` that none of the coordinates in a
fixed index set `S : Finset (Fin T)` produces the flip mask `singleFlip v₀`. -/
private theorem pi_evoStep_all_ne_singleFlip {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (T : ℕ) (v₀ : V) (S : Finset (Fin T)) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ evoStepPMF V hn)).toOuterMeasure
      {evos | ∀ t ∈ S, (evos t).2 ≠ singleFlip v₀}).toReal =
      (1 - (flipMaskPMF V hn (singleFlip v₀)).toReal) ^ S.card := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  trans (∑ evos : Fin T → EvoStepRand V, ∏ t : Fin T,
    if t ∈ S ∧ (evos t).2 = singleFlip v₀ then (0 : ℝ) else
      (evoStepPMF V hn (evos t)).toReal)
  · refine Finset.sum_congr rfl fun evos _ ↦ ?_
    by_cases hcond : evos ∈ {evos : Fin T → EvoStepRand V | ∀ t ∈ S, (evos t).2 ≠ singleFlip v₀}
    · rw [ite_eq_left hcond]
      simp only [Set.mem_ofPred_eq] at hcond
      simp only [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      by_cases ht : t ∈ S
      · simp [ht, hcond t ht]
      · simp [ht]
    · rw [ite_eq_right hcond]
      simp only [Set.mem_ofPred_eq] at hcond
      push Not at hcond
      obtain ⟨t, htS, hteq⟩ := hcond
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [htS, hteq])
  rw [← Fintype.prod_sum (fun (t : Fin T) (a : EvoStepRand V) ↦
    if t ∈ S ∧ a.2 = singleFlip v₀ then (0 : ℝ) else (evoStepPMF V hn a).toReal)]
  have hcoord : ∀ t : Fin T,
      (∑ a : EvoStepRand V,
        if t ∈ S ∧ a.2 = singleFlip v₀ then (0 : ℝ) else (evoStepPMF V hn a).toReal) =
      if t ∈ S then 1 - (flipMaskPMF V hn (singleFlip v₀)).toReal else 1 := by
    intro t
    have htotal : (∑ a : EvoStepRand V, (evoStepPMF V hn a).toReal) = 1 :=
      Cslib.Probability.PMF.sum_toReal (evoStepPMF V hn)
    by_cases ht : t ∈ S
    · rw [ite_eq_left ht]
      have hmask_sum :
          (∑ a : EvoStepRand V, if a.2 = singleFlip v₀ then (evoStepPMF V hn a).toReal else 0) =
          (flipMaskPMF V hn (singleFlip v₀)).toReal := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ sel : Bool × Fin (Fintype.card V),
            (∑ m : V → Bool, if m = singleFlip v₀ then (evoStepPMF V hn (sel, m)).toReal else 0) =
            ((2 * Fintype.card V : ENNReal)⁻¹).toReal *
              (flipMaskPMF V hn (singleFlip v₀)).toReal := by
          intro sel
          rw [Finset.sum_eq_single (singleFlip v₀)]
          · simp [evoStepPMF_apply, ENNReal.toReal_mul]
          · intro m _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        have hcardR : (2 * Fintype.card V : ℝ) ≠ 0 := by positivity
        rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
        push_cast
        field_simp
      have hsplit :
          (∑ a : EvoStepRand V,
            if t ∈ S ∧ a.2 = singleFlip v₀ then (0 : ℝ) else (evoStepPMF V hn a).toReal) +
          (∑ a : EvoStepRand V,
            if a.2 = singleFlip v₀ then (evoStepPMF V hn a).toReal else 0) =
          ∑ a : EvoStepRand V, (evoStepPMF V hn a).toReal := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a.2 = singleFlip v₀ <;> simp [ht, ha]
      linarith
    · rw [ite_eq_right ht]
      simpa [ht] using htotal
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  congr 1
  ext t; simp

/-- **Master decoupling identity**: for any adaptive target element `tgtElem` depending only on
strict prefixes, any event `C` depending solely on the coin-flip tape `Fin T → Bool`, and any
coin-determined index set `S : (Fin T → Bool) → Finset (Fin T)` of constant cardinality `H` on
`C`, the joint probability that `coins ∈ C` and `mask t ≠ singleFlip (tgtElem t)` for all
`t ∈ S coins` equals `Pr[C] * (1 - q) ^ H ≤ Pr[C] * δ` whenever `H ≥ e n log(1 / δ)`. -/
theorem stEvo_adaptive_miss_eq {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (p : I) (T H : ℕ) (v₀ : V)
    (tgtElem : ∀ t : Fin T, (Fin t.1 → StEvoStepRand V) → V)
    (C : Set (Fin T → Bool)) (S : (Fin T → Bool) → Finset (Fin T))
    (hScard : ∀ coins ∈ C, (S coins).card = H) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)).toOuterMeasure
      {r | (fun i ↦ (r i).1) ∈ C ∧
        ∀ t ∈ S (fun i ↦ (r i).1), (r t).2.2 ≠ singleFlip (tgtElem t (prefixOf r t))}).toReal =
      ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)).toOuterMeasure
        C).toReal * (1 - (flipMaskPMF V hn (singleFlip v₀)).toReal) ^ H := by
  classical
  let τ : ∀ t : Fin T, (Fin t.1 → StEvoStepRand V) → (StEvoStepRand V ≃ StEvoStepRand V) :=
    fun t pref ↦ stEvoMaskEquiv (Equiv.swap (tgtElem t pref) v₀)
  have hτ_pres : ∀ (t : Fin T) (pref : Fin t.1 → StEvoStepRand V) (a : StEvoStepRand V),
      stEvoStepPMF V hn p (τ t pref a) = stEvoStepPMF V hn p a :=
    fun t pref a ↦ stEvoStepPMF_stEvoMaskEquiv hn p _ a
  let E_canon : Set (Fin T → StEvoStepRand V) :=
    {u | (fun i ↦ (u i).1) ∈ C ∧ ∀ t ∈ S (fun i ↦ (u i).1), (u t).2.2 ≠ singleFlip v₀}
  have hpre :
      {r : Fin T → StEvoStepRand V | (fun i ↦ (r i).1) ∈ C ∧
        ∀ t ∈ S (fun i ↦ (r i).1), (r t).2.2 ≠ singleFlip (tgtElem t (prefixOf r t))} =
      triangularMap τ ⁻¹' E_canon := by
    ext r
    have hcoinEq : (fun i : Fin T ↦ (triangularMap τ r i).1) = fun i ↦ (r i).1 := by
      funext i; rw [triangularMap_apply]; rfl
    simp only [Set.mem_preimage, E_canon, Set.mem_ofPred_eq, hcoinEq]
    refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ not_congr ?_
    rw [triangularMap_apply]
    change (r t).2.2 = singleFlip (tgtElem t (prefixOf r t)) ↔
      maskPermEquiv (Equiv.swap (tgtElem t (prefixOf r t)) v₀) (r t).2.2 = singleFlip v₀
    have hinv : maskPermEquiv (Equiv.swap (tgtElem t (prefixOf r t)) v₀)
        (singleFlip (tgtElem t (prefixOf r t))) = singleFlip v₀ := by
      funext x
      rw [maskPermEquiv_apply]
      exact congrFun (singleFlip_comp_swap (tgtElem t (prefixOf r t)) v₀) x
    rw [← hinv]
    exact (maskPermEquiv (Equiv.swap (tgtElem t (prefixOf r t)) v₀)).injective.eq_iff.symm
  rw [hpre, pi_toOuterMeasure_preimage_triangularMap (stEvoStepPMF V hn p) τ hτ_pres E_canon]
  -- Factor `Fin T → Bool × EvoStepRand V` as `(Fin T → Bool) × (Fin T → EvoStepRand V)`
  let factorEquiv : (Fin T → StEvoStepRand V) ≃ (Fin T → Bool) × (Fin T → EvoStepRand V) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      invFun := fun pair i ↦ (pair.1 i, pair.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [← Equiv.sum_comp factorEquiv.symm, Fintype.sum_prod_type]
  have hpi_factor : ∀ (coins : Fin T → Bool) (evos : Fin T → EvoStepRand V),
      (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)
          (factorEquiv.symm (coins, evos))).toReal =
      (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p) coins).toReal *
      (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ evoStepPMF V hn) evos).toReal := by
    intro coins evos
    simp only [Cslib.Probability.PMF.pi_apply, factorEquiv,
      Equiv.coe_fn_symm_mk, stEvoStepPMF_apply, Finset.prod_mul_distrib, ENNReal.toReal_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun coins _ ↦ ?_
  by_cases hC : coins ∈ C
  · rw [ite_eq_left hC]
    have hevo := pi_evoStep_all_ne_singleFlip hn T v₀ (S coins)
    rw [hScard coins hC, Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hevo
    rw [← hevo, Finset.mul_sum]
    refine Finset.sum_congr rfl fun evos _ ↦ ?_
    have hmem : factorEquiv.symm (coins, evos) ∈ E_canon ↔
        evos ∈ {evos | ∀ t ∈ S coins, (evos t).2 ≠ singleFlip v₀} := by
      simp [E_canon, factorEquiv, hC]
    by_cases he : evos ∈ {evos | ∀ t ∈ S coins, (evos t).2 ≠ singleFlip v₀}
    · rw [ite_eq_left (hmem.mpr he), ite_eq_left he, hpi_factor]
    · rw [ite_eq_right (fun h ↦ he (hmem.mp h)), ite_eq_right he, mul_zero]
  · rw [ite_eq_right hC, zero_mul]
    refine Finset.sum_eq_zero fun evos _ ↦ ?_
    have hnot : factorEquiv.symm (coins, evos) ∉ E_canon := by
      intro h; exact hC h.1
    rw [ite_eq_right hnot]

/-- Upper-bound corollary of `stEvo_adaptive_miss_eq` when `H ≥ e n log(1 / δ)`. -/
theorem stEvo_adaptive_miss_le {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (p : I) (T H : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hH : Real.exp 1 * (Fintype.card V : ℝ) * Real.log (1 / δ) ≤ (H : ℝ))
    (tgtElem : ∀ t : Fin T, (Fin t.1 → StEvoStepRand V) → V)
    (C : Set (Fin T → Bool)) (S : (Fin T → Bool) → Finset (Fin T))
    (hScard : ∀ coins ∈ C, (S coins).card = H) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)).toOuterMeasure
      {r | (fun i ↦ (r i).1) ∈ C ∧
        ∀ t ∈ S (fun i ↦ (r i).1), (r t).2.2 ≠ singleFlip (tgtElem t (prefixOf r t))}).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)).toOuterMeasure
        C).toReal * δ := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [stEvo_adaptive_miss_eq hn p T H v₀ tgtElem C S hScard]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hq : 1 / (Real.exp 1 * (Fintype.card V : ℝ)) ≤ (flipMaskPMF V hn (singleFlip v₀)).toReal :=
    flipMaskPMF_singleFlip_toReal_ge hn v₀
  have h1q_nonneg : 0 ≤ 1 - (flipMaskPMF V hn (singleFlip v₀)).toReal := by
    have hle1 : (flipMaskPMF V hn (singleFlip v₀)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa only [ENNReal.ofReal_one] using PMF.coe_le_one _ _)
    linarith
  have hpow : (1 - (flipMaskPMF V hn (singleFlip v₀)).toReal) ^ H ≤
      (1 - 1 / (Real.exp 1 * (Fintype.card V : ℝ))) ^ H :=
    pow_le_pow_left₀ h1q_nonneg (by linarith) H
  exact hpow.trans (one_sub_inv_exp_mul_pow_le hn hδ hH)

/-! ## Repaired Claim 2 (`claim:Ft`) and Repaired Lemma 6 (`main.tex:1085-1089`) -/

/-- **Repaired Claim 2** (`claim:Ft`, `main.tex:1068-1071`): with `ℓ₀ = 0`, `0 < H`, and
`H ≥ e n log(1 / δ)`, let `E_t` be the event that `ω` increments at iteration `t` and `F_t` be
the event that at least one heads iteration in the completed phase `≤ t` hits its target element
`tgtElem`. Then `Pr[E_t ∩ F_t] ≥ (1 - δ) * Pr[E_t]` (so `Pr[F_t | E_t] ≥ 1 - δ` whenever
`Pr[E_t] > 0`). -/
theorem claim2_repaired {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (p : I) {T H : ℕ} (hHpos : 0 < H) {δ : ℝ} (hδ : 0 < δ)
    (hH : Real.exp 1 * (Fintype.card V : ℝ) * Real.log (1 / δ) ≤ (H : ℝ))
    (t : Fin T) (tgtElem : ∀ s : Fin T, (Fin s.1 → StEvoStepRand V) → V) :
    let π := Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)
    let E_t : Set (Fin T → StEvoStepRand V) :=
      {r | (r t).1 = true ∧ (coinCountBefore (fun i ↦ (r i).1) t + 1) % H = 0}
    let F_t : Set (Fin T → StEvoStepRand V) :=
      {r | ∃ s ≤ t, (r s).1 = true ∧
        coinCountBefore (fun i ↦ (r i).1) s / H = coinCountBefore (fun i ↦ (r i).1) t / H ∧
        (r s).2.2 = singleFlip (tgtElem s (prefixOf r s))}
    (1 - δ) * (π.toOuterMeasure E_t).toReal ≤ (π.toOuterMeasure (E_t ∩ F_t)).toReal := by
  classical
  dsimp only
  let π := Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)
  let πc := Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)
  let C : Set (Fin T → Bool) := {coins | coins t = true ∧ (coinCountBefore coins t + 1) % H = 0}
  let S : (Fin T → Bool) → Finset (Fin T) :=
    fun coins ↦ phaseIndices coins H (coinCountBefore coins t / H)
  let E_t : Set (Fin T → StEvoStepRand V) :=
    {r | (r t).1 = true ∧ (coinCountBefore (fun i ↦ (r i).1) t + 1) % H = 0}
  let F_t : Set (Fin T → StEvoStepRand V) :=
    {r | ∃ s ≤ t, (r s).1 = true ∧
      coinCountBefore (fun i ↦ (r i).1) s / H = coinCountBefore (fun i ↦ (r i).1) t / H ∧
      (r s).2.2 = singleFlip (tgtElem s (prefixOf r s))}
  have hScard : ∀ coins ∈ C, (S coins).card = H := by
    intro coins ⟨ht, hend⟩
    have hlt : coinCountBefore coins t < coinCount coins := coinCountBefore_lt_coinCount coins ht
    have hge : (coinCountBefore coins t / H + 1) * H ≤ coinCount coins := by
      have hdiv : (coinCountBefore coins t + 1) / H = coinCountBefore coins t / H + 1 := by
        rw [Nat.succ_div, ite_eq_left (Nat.dvd_iff_mod_eq_zero.mpr hend)]
      have hmul : (coinCountBefore coins t + 1) / H * H = coinCountBefore coins t + 1 :=
        Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr hend)
      rw [← hdiv, hmul]
      exact hlt
    exact card_phaseIndices_eq coins hHpos hge
  have hmiss := stEvo_adaptive_miss_le hn p T H hδ hH tgtElem C S hScard
  have hE_eq_C : (π.toOuterMeasure E_t).toReal = (πc.toOuterMeasure C).toReal := by
    have hmap : π.map (fun r i ↦ (r i).1) = πc := by
      have h1 := (Cslib.Probability.PMF.pi_map (fun _ : Fin T ↦ stEvoStepPMF V hn p)
        (fun _ r ↦ r.1)).symm
      have hfst : (stEvoStepPMF V hn p).map Prod.fst = Cslib.Probability.PMF.coin p := by
        unfold stEvoStepPMF
        exact Cslib.Probability.PMF.map_fst_bind_pair _ _
      simpa [π, πc, hfst] using h1
    rw [← hmap, toOuterMeasure_map_eq_preimage]
    rfl
  have hdiff_sub : E_t \ F_t ⊆
      {r | (fun i ↦ (r i).1) ∈ C ∧
        ∀ s ∈ S (fun i ↦ (r i).1), (r s).2.2 ≠ singleFlip (tgtElem s (prefixOf r s))} := by
    rintro r ⟨⟨ht, hend⟩, hnotF⟩
    refine ⟨⟨ht, hend⟩, fun s hs heq ↦ hnotF ?_⟩
    have hsle : s ≤ t := le_of_mem_phaseIndices_of_end (fun i ↦ (r i).1) ht hend hs
    exact ⟨s, hsle, (Finset.mem_filter.mp hs).2.1, (Finset.mem_filter.mp hs).2.2, heq⟩
  have hdiff_le : (π.toOuterMeasure (E_t \ F_t)).toReal ≤ (π.toOuterMeasure E_t).toReal * δ := by
    have h1 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := π.toOuterMeasure) hdiff_sub)
    exact h1.trans (hmiss.trans_eq (by rw [hE_eq_C]))
  have hsplit : (π.toOuterMeasure (E_t ∩ F_t)).toReal + (π.toOuterMeasure (E_t \ F_t)).toReal =
      (π.toOuterMeasure E_t).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hE : r ∈ E_t <;> by_cases hF : r ∈ F_t <;> simp [hE, hF]
  linarith

/-- **Repaired Lemma 6** (`main.tex:1085-1089`): if `T ≥ max(2 H K / p, 8 log(1 / δ) / p)` with
`p ∈ (0, 1]` and `δ > 0`, then for `T` independent `Bernoulli(p)` variables `Y_i`,
`Pr[∑ Y_i < H * K] ≤ δ`. -/
theorem lemma6_repaired {H K T : ℕ} {p : I} (hp : 0 < (p : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hT1 : 2 * (H : ℝ) * (K : ℝ) / (p : ℝ) ≤ (T : ℝ))
    (hT2 : 8 * Real.log (1 / δ) / (p : ℝ) ≤ (T : ℝ)) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)).toOuterMeasure
      {y | (∑ i : Fin T, if y i then (1 : ℝ) else 0) < ((H * K : ℕ) : ℝ)}).toReal ≤ δ := by
  have hpt : (Cslib.Probability.PMF.coin p true).toReal = (p : ℝ) := by
    simp [Cslib.Probability.PMF.coin_apply_toReal]
  set μ : ℝ := (T : ℝ) * (Cslib.Probability.PMF.coin p true).toReal
  have hμ_eq : μ = (T : ℝ) * (p : ℝ) := by simp [μ, hpt]
  have hHK_le : ((H * K : ℕ) : ℝ) ≤ (1 - 1 / 2) * μ := by
    rw [Nat.cast_mul, hμ_eq]
    have h1 : 2 * (H : ℝ) * (K : ℝ) ≤ (T : ℝ) * (p : ℝ) := (div_le_iff₀ hp).mp hT1
    linarith
  have hsub :
      {y : Fin T → Bool | (∑ i : Fin T, if y i then (1 : ℝ) else 0) < ((H * K : ℕ) : ℝ)} ⊆
      {y : Fin T → Bool | (∑ i : Fin T, if y i then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * μ} :=
    fun _ hy ↦ (le_of_lt hy).trans hHK_le
  have hmono :
      ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)).toOuterMeasure
        {y | (∑ i : Fin T, if y i then (1 : ℝ) else 0) < ((H * K : ℕ) : ℝ)}).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)).toOuterMeasure
        {y | (∑ i : Fin T, if y i then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * μ}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  have hchern := chernoff_lower_tail T (Cslib.Probability.PMF.coin p) (η := 1 / 2) (by norm_num)
  have hexp : Real.exp (-((1 / 2 : ℝ) ^ 2 * μ / 2)) ≤ δ := by
    refine exp_neg_le_of_log_inv_le hδ ?_
    rw [hμ_eq]
    have h2 : 8 * Real.log (1 / δ) ≤ (T : ℝ) * (p : ℝ) := (div_le_iff₀ hp).mp hT2
    linarith
  exact hmono.trans (hchern.trans hexp)

/-- When `H = stEvoBlockLen n δ` and `2 ≤ n * K` with `δ ∈ (0, 1)`, the single condition
`T ≥ 2 H K / p` already implies `T ≥ 8 log(1 / δ) / p`, so Lemma 6 holds directly. -/
theorem lemma6_repaired_of_ge_two {n K T : ℕ} {p : I} (hp : 0 < (p : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hnK : 2 ≤ n * K)
    (hT : 2 * (stEvoBlockLen n δ : ℝ) * (K : ℝ) / (p : ℝ) ≤ (T : ℝ)) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)).toOuterMeasure
      {y | (∑ i : Fin T, if y i then (1 : ℝ) else 0) <
        ((stEvoBlockLen n δ * K : ℕ) : ℝ)}).toReal ≤ δ := by
  refine lemma6_repaired hp hδ0 hT (le_trans ?_ hT)
  refine div_le_div_of_nonneg_right ?_ hp.le
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  have hceil : Real.exp 1 * (n : ℝ) * Real.log (1 / δ) ≤ (stEvoBlockLen n δ : ℝ) :=
    Nat.le_ceil _
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hnKR : (2 : ℝ) ≤ (n : ℝ) * (K : ℝ) := by exact_mod_cast hnK
  calc
    8 * Real.log (1 / δ) = 2 * 2 * 2 * Real.log (1 / δ) := by ring
    _ ≤ 2 * Real.exp 1 * ((n : ℝ) * (K : ℝ)) * Real.log (1 / δ) := by
          have h1 : 2 * (2 : ℝ) ≤ 2 * Real.exp 1 := by linarith
          have h2 : (4 : ℝ) * 2 ≤ (2 * Real.exp 1) * ((n : ℝ) * (K : ℝ)) := by nlinarith
          nlinarith
    _ = 2 * (Real.exp 1 * (n : ℝ) * Real.log (1 / δ)) * (K : ℝ) := by ring
    _ ≤ 2 * (stEvoBlockLen n δ : ℝ) * (K : ℝ) := by
          have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          nlinarith

/-! ## Adaptive Phase Invariant, Repaired Lemma 5, and Repaired Theorem 2 -/

/-- Adaptive target element for `st-evo-SMC` at any state `st`: when `st.ω ≤ |V|`, if
`f(G_ω ∪ {o}) ≥ (1/2) f(O)`, target `o`; otherwise target the density-maximizing element of
`O \ (G_ω ∪ {o})`. -/
private noncomputable def stAdaptiveElem {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (O : Finset V) (o : V) (st : StEvoPool V) : V := by
  classical
  exact if hω : st.ω < Fintype.card V + 1 then
    let X := st.pool.G ⟨st.ω, hω⟩
    if (1 / 2 : ℝ) * inst.f O ≤ inst.f (insert o X) then o
    else if hne : (O \ insert o X).Nonempty then bestDensityElem inst O X o hne
    else o
  else o

/-- Deterministic phase-by-phase invariant for `st-evo-SMC` (`ℓ₀ = 0`, `0 < H`):
for any `k ≤ K_β`, if every phase `j < k` contains a heads iteration hitting `stAdaptiveElem`,
then at every time `s ≤ T` with `k * H ≤ coinCount (prefix r s)` either the pool at time `s`
already holds a `1/2`-approximation, OR `k < K_β` and `G_k` satisfies the density lower bound. -/
private theorem stEvo_phase_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) {H T : ℕ} (hH : 0 < H)
    {O : Finset V} {o : V} (hO : inst.IsFeasible O) (ho : o ∈ O)
    (homax : ∀ e ∈ O, inst.c e ≤ inst.c o) (hfO_pos : 0 < inst.f O)
    (hfo : inst.f {o} < (1 / 2 : ℝ) * inst.f O)
    (r : Fin T → StEvoStepRand V) :
    ∀ k ≤ inst.maxFeasibleCard,
      (∀ j < k, ∃ t ∈ phaseIndices (fun i ↦ (r i).1) H j,
        (r t).2.2 = singleFlip (stAdaptiveElem inst O o
          (stEvoRunPrefix inst augAfterUpdate 0 H t.1 (prefixOf r t)))) →
      ∀ (s : ℕ) (hs : s ≤ T),
        k * H ≤ coinCount (fun i : Fin s ↦ (r ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩).1) →
        let poolS := (stEvoRunPrefix inst augAfterUpdate 0 H s
          (fun i : Fin s ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩)).pool
        (1 / 2 : ℝ) * inst.f O ≤ poolS.bestVal inst ∨
          ∃ hk : k < inst.maxFeasibleCard,
            let idx : Fin (Fintype.card V + 1) :=
              ⟨k, Nat.lt_succ_of_lt (lt_of_lt_of_le hk inst.maxFeasibleCard_le_card)⟩
            (poolS.G idx).card = k ∧
              inst.cost (poolS.G idx) < inst.cost O - inst.c o ∧
              inst.cost (poolS.G idx) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
                inst.f (poolS.G idx) := by
  have hO_ne_sing : O ≠ {o} := by intro hEq; rw [hEq] at hfO_pos hfo; linarith
  have hden_pos : 0 < inst.cost O - inst.c o := inst.cost_sub_pos_of_ne_singleton ho hO_ne_sing
  have hK_pos : 0 < inst.maxFeasibleCard :=
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨o, ho⟩) (inst.card_le_maxFeasibleCard hO)
  intro k
  induction k with
  | zero =>
    intro _ _ s hs _
    right
    refine ⟨hK_pos, ?_⟩
    have hvalidS := stEvoRunPrefix_valid inst augAfterUpdate 0 H s
      (fun i : Fin s ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩)
    have hG0 := hvalidS.G_zero_eq_empty
    have hidx0 : (⟨0, Nat.lt_succ_of_lt
        (lt_of_lt_of_le hK_pos inst.maxFeasibleCard_le_card)⟩ : Fin (Fintype.card V + 1)) = 0 := rfl
    dsimp only
    rw [hidx0, hG0, Finset.card_empty, inst.cost_empty, zero_div, zero_mul, inst.empty_eq_zero]
    exact ⟨rfl, hden_pos, le_rfl⟩
  | succ m ih =>
    intro hmK hhits s hs hcountS
    let rS : Fin s → StEvoStepRand V := fun i ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩
    let poolS := (stEvoRunPrefix inst augAfterUpdate 0 H s rS).pool
    have hvalidS : poolS.Valid inst := stEvoRunPrefix_valid inst augAfterUpdate 0 H s rS
    by_cases hwonS : (1 / 2 : ℝ) * inst.f O ≤ poolS.bestVal inst
    · exact Or.inl hwonS
    · obtain ⟨t, htPhase, htHit⟩ := hhits m (Nat.lt_succ_self m)
      have htCoin : (r t).1 = true := (Finset.mem_filter.mp htPhase).2.1
      have htDiv : coinCountBefore (fun i ↦ (r i).1) t / H = m :=
        (Finset.mem_filter.mp htPhase).2.2
      have ht_before_ge : m * H ≤ coinCountBefore (fun i ↦ (r i).1) t := by
        rw [← htDiv, mul_comm]; exact Nat.mul_div_le _ _
      have ht_before_lt : coinCountBefore (fun i ↦ (r i).1) t < (m + 1) * H := by
        have hlt := Nat.lt_div_mul_add (a := coinCountBefore (fun i ↦ (r i).1) t) hH
        rw [htDiv] at hlt
        linarith
      -- Show `t.1 < s`: otherwise `coinCount rS ≤ coinCountBefore r t < (m + 1) * H`.
      have hts : t.1 < s := by
        by_contra hge
        push Not at hge
        have hle_cc : coinCount (fun i : Fin s ↦ (rS i).1) ≤
            coinCountBefore (fun i ↦ (r i).1) t := by
          unfold coinCountBefore coinCount
          let emb : Fin s ↪ Fin t.1 :=
            ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hge⟩,
              fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hsub : (Finset.univ.filter fun i : Fin s ↦ (rS i).1 = true).map emb ⊆
              Finset.univ.filter fun i : Fin t.1 ↦ prefixOf (fun j ↦ (r j).1) t i = true := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [prefixOf_apply]; exact (Finset.mem_filter.mp hi).2⟩
          simpa only [Finset.card_map] using Finset.card_le_card hsub
        dsimp only [rS] at hle_cc
        omega
      let rPrev : Fin t.1 → StEvoStepRand V := fun i ↦ r ⟨i.1, Nat.lt_trans i.2 t.2⟩
      have hpref_eq : prefixOf r t = rPrev := funext fun i ↦ prefixOf_apply r t i
      have hcc_eq : coinCountBefore (fun i ↦ (r i).1) t = coinCount (fun i ↦ (rPrev i).1) := by
        unfold coinCountBefore
        congr 1
        funext i
        exact prefixOf_apply (fun j ↦ (r j).1) t i
      rw [hpref_eq] at htHit
      -- Apply I.H. at time `t.1` (`m * H ≤ coinCountBefore r t`)
      have hih := ih (Nat.le_of_succ_le hmK) (fun j hj ↦ hhits j (Nat.lt_succ_of_lt hj))
        t.1 (Nat.le_of_lt t.2) (hcc_eq ▸ ht_before_ge)
      let stPrev := stEvoRunPrefix inst augAfterUpdate 0 H t.1 rPrev
      let stAfter := stEvoRunPrefix inst augAfterUpdate 0 H (t.1 + 1)
        (fun i : Fin (t.1 + 1) ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt t.2)⟩)
      have hmono_prev_S : stPrev.pool.bestVal inst ≤ poolS.bestVal inst :=
        stEvoRunPrefix_bestVal_mono inst augAfterUpdate 0 H r (Nat.le_of_lt hts) hs
      have hmono_after_S : stAfter.pool.bestVal inst ≤ poolS.bestVal inst :=
        stEvoRunPrefix_bestVal_mono inst augAfterUpdate 0 H r (Nat.succ_le_of_lt hts) hs
      rcases hih with hwonPrev | ⟨hm_lt, hGm_card, hGm_cost, hGm_bound⟩
      · exact Or.inl (hwonPrev.trans hmono_prev_S)
      · have hnotWonAfter : ¬ (1 / 2 : ℝ) * inst.f O ≤ stAfter.pool.bestVal inst :=
          fun h ↦ hwonS (h.trans hmono_after_S)
        have hvalidAfter : stAfter.pool.Valid inst :=
          stEvoRunPrefix_valid inst augAfterUpdate 0 H _ _
        have hωPrev : stPrev.ω = m := by
          rw [stEvoRunPrefix_ω_eq_div inst augAfterUpdate hH, ← hcc_eq]
          exact htDiv
        have hm_lt_n : m < Fintype.card V := lt_of_lt_of_le hm_lt inst.maxFeasibleCard_le_card
        let idxM : Fin (Fintype.card V + 1) := ⟨m, Nat.lt_succ_of_lt hm_lt_n⟩
        set X := stPrev.pool.G idxM
        change X.card = m at hGm_card
        change inst.cost X < inst.cost O - inst.c o at hGm_cost
        change inst.cost X / (2 * (inst.cost O - inst.c o)) * inst.f O ≤ inst.f X at hGm_bound
        have hS_selected : (if (r t).1 then
            if hω : stPrev.ω < Fintype.card V + 1 then stPrev.pool.G ⟨stPrev.ω, hω⟩ else ∅
            else stPrev.pool.select (r t).2.1) = X := by
          have hωlt : stPrev.ω < Fintype.card V + 1 := hωPrev.symm ▸ Nat.lt_succ_of_lt hm_lt_n
          rw [ite_eq_left htCoin, dite_eq_left hωlt]
          congr 1; ext; exact hωPrev
        by_cases hhalf_o : (1 / 2 : ℝ) * inst.f O ≤ inst.f (insert o X)
        · -- Case B: hitting `o` directly wins at `t + 1`
          have htgt : stAdaptiveElem inst O o stPrev = o := by
            have hωlt : stPrev.ω < Fintype.card V + 1 := hωPrev.symm ▸ Nat.lt_succ_of_lt hm_lt_n
            unfold stAdaptiveElem
            rw [dite_eq_left hωlt]
            have hGeq : stPrev.pool.G ⟨stPrev.ω, hωlt⟩ = X := by congr 1; ext; exact hωPrev
            rw [hGeq]
            exact ite_eq_left hhalf_o
          have hoX : o ∉ X := by
            intro hmem
            rw [Finset.insert_eq_of_mem hmem] at hhalf_o
            exact hwonS ((hhalf_o.trans (stPrev.pool.f_G_le_bestVal inst idxM)).trans hmono_prev_S)
          have hS'_eq : applyFlip X (r t).2.2 = insert o X := by
            rw [htHit, htgt]
            exact applyFlip_singleFlip_of_notMem hoX
          have hS'_feas : inst.IsFeasible (insert o X) := by
            rw [inst.isFeasible_iff, inst.cost_insert hoX]
            have hOβ : inst.cost O ≤ inst.β := (inst.isFeasible_iff O).mp hO
            linarith
          have hfF := (evoUpdate_ge_candidate inst augAfterUpdate stPrev.pool hS'_feas).1
          have hpoolAfter :
              stAfter.pool = evoUpdate inst augAfterUpdate stPrev.pool (insert o X) := by
            change evoUpdate inst augAfterUpdate stPrev.pool
              (applyFlip (if (r t).1 then
                if hω : stPrev.ω < Fintype.card V + 1 then stPrev.pool.G ⟨stPrev.ω, hω⟩ else ∅
                else stPrev.pool.select (r t).2.1) (r t).2.2) = _
            rw [hS_selected, hS'_eq]
          have hwonAfter : (1 / 2 : ℝ) * inst.f O ≤ stAfter.pool.bestVal inst := by
            rw [hpoolAfter]
            exact hhalf_o.trans (hfF.trans
              ((evoUpdate inst augAfterUpdate stPrev.pool (insert o X)).f_F_le_bestVal inst _))
          exact Or.inl (hwonAfter.trans hmono_after_S)
        · -- Case A: hitting density-maximizing `v ∈ O \ (X ∪ {o})` advances to `m + 1`
          right
          push Not at hhalf_o
          have hne : (O \ insert o X).Nonempty :=
            inst.sdiff_insert_nonempty_of_cost_lt ho hGm_cost
          set v := bestDensityElem inst O X o hne
          have htgt : stAdaptiveElem inst O o stPrev = v := by
            have hωlt : stPrev.ω < Fintype.card V + 1 := hωPrev.symm ▸ Nat.lt_succ_of_lt hm_lt_n
            unfold stAdaptiveElem
            rw [dite_eq_left hωlt]
            have hGeq : stPrev.pool.G ⟨stPrev.ω, hωlt⟩ = X := by congr 1; ext; exact hωPrev
            rw [hGeq, ite_eq_right (not_le.mpr hhalf_o), dite_eq_left hne]
          obtain ⟨hvmem, hvmax⟩ := bestDensityElem_spec inst O X o hne
          have hvO : v ∈ O := (Finset.mem_sdiff.mp hvmem).1
          have hvX : v ∉ X := fun h ↦ (Finset.mem_sdiff.mp hvmem).2 (Finset.mem_insert_of_mem h)
          have hS'_eq : applyFlip X (r t).2.2 = insert v X := by
            rw [htHit, htgt]
            exact applyFlip_singleFlip_of_notMem hvX
          have hS'_feas : inst.IsFeasible (insert v X) := by
            rw [inst.isFeasible_iff, inst.cost_insert hvX]
            have hvo : inst.c v ≤ inst.c o := homax v hvO
            have hOβ : inst.cost O ≤ inst.β := (inst.isFeasible_iff O).mp hO
            linarith
          have hS'_card : (insert v X).card = m + 1 := by
            rw [Finset.card_insert_of_notMem hvX, hGm_card]
          have hm1_le_n : m + 1 ≤ Fintype.card V := by
            rw [← hS'_card]; exact Finset.card_le_univ _
          let idxNext : Fin (Fintype.card V + 1) := ⟨m + 1, Nat.lt_succ_of_le hm1_le_n⟩
          have hpoolAfter :
              stAfter.pool = evoUpdate inst augAfterUpdate stPrev.pool (insert v X) := by
            change evoUpdate inst augAfterUpdate stPrev.pool
              (applyFlip (if (r t).1 then
                if hω : stPrev.ω < Fintype.card V + 1 then stPrev.pool.G ⟨stPrev.ω, hω⟩ else ∅
                else stPrev.pool.select (r t).2.1) (r t).2.2) = _
            rw [hS_selected, hS'_eq]
          have hgAfter : inst.surrogate (insert v X) ≤ inst.surrogate (stAfter.pool.G idxNext) := by
            have hidx_eq : idxNext = ⟨(insert v X).card,
                Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ := by
              ext; simp [idxNext, hS'_card]
            rw [hpoolAfter, hidx_eq]
            exact (evoUpdate_ge_candidate inst augAfterUpdate stPrev.pool hS'_feas).2
          have hadv := density_step_advance inst hO ho homax hfO_pos hden_pos hvmem hvmax hhalf_o
            hGm_bound hvalidAfter (idxNext := idxNext) hgAfter hnotWonAfter
          have hgMonoS : inst.surrogate (stAfter.pool.G idxNext) ≤
              inst.surrogate (poolS.G idxNext) :=
            stEvoRunPrefix_surrogate_G_mono inst augAfterUpdate 0 H r idxNext
              (Nat.succ_le_of_lt hts) hs
          have hsame := density_step_same_slot inst hfO_pos hden_pos hvalidS (idx := idxNext)
            hgMonoS hadv.2.1 hadv.2.2.2 hwonS
          exact ⟨hadv.1, hsame⟩

/-- **Repaired Lemma 5** (`lem:Xt-bpo`, `main.tex:1073-1080`): for any `δ > 0`, block length
`0 < H` with `H ≥ e n log(1 / δ)`, and `f({o}) < (1/2) f(O)`, at every iteration `t ≤ T`, with
probability at least `1 - K_β * δ`, EITHER the pool at time `t` already holds a
`1/2`-approximation OR `ω(t) < K_β` and `X_t = G_{ω(t)}` satisfies
`f(X_t) ≥ (c(X_t) / (2 (c(O) - c(o)))) * f(O)`. (Setting `δ = ε / K_β` gives probability
`≥ 1 - ε`.) -/
theorem lemma5_repaired {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (hn : 0 < Fintype.card V) (p : I)
    {H T : ℕ} (hHpos : 0 < H) {δ : ℝ} (hδ : 0 < δ)
    (hH : Real.exp 1 * (Fintype.card V : ℝ) * Real.log (1 / δ) ≤ (H : ℝ))
    {O : Finset V} {o : V} (hO : inst.IsFeasible O) (ho : o ∈ O)
    (homax : ∀ e ∈ O, inst.c e ≤ inst.c o) (hfO_pos : 0 < inst.f O)
    (hfo : inst.f {o} < (1 / 2 : ℝ) * inst.f O) {t : ℕ} (ht : t ≤ T) :
    1 - (inst.maxFeasibleCard : ℝ) * δ ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)).toOuterMeasure
        {r |
          let st := stEvoRunPrefix inst augAfterUpdate 0 H t
            (fun i : Fin t ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩)
          (1 / 2 : ℝ) * inst.f O ≤ st.pool.bestVal inst ∨
            ∃ hω : st.ω < inst.maxFeasibleCard,
              let idx : Fin (Fintype.card V + 1) :=
                ⟨st.ω, Nat.lt_succ_of_lt (lt_of_lt_of_le hω inst.maxFeasibleCard_le_card)⟩
              inst.cost (st.pool.G idx) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
                inst.f (st.pool.G idx)}).toReal := by
  classical
  let π := Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)
  let Good : Set (Fin T → StEvoStepRand V) :=
    {r |
      let st := stEvoRunPrefix inst augAfterUpdate 0 H t
        (fun i : Fin t ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩)
      (1 / 2 : ℝ) * inst.f O ≤ st.pool.bestVal inst ∨
        ∃ hω : st.ω < inst.maxFeasibleCard,
          let idx : Fin (Fintype.card V + 1) :=
            ⟨st.ω, Nat.lt_succ_of_lt (lt_of_lt_of_le hω inst.maxFeasibleCard_le_card)⟩
          inst.cost (st.pool.G idx) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
            inst.f (st.pool.G idx)}
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl π Good
  suffices hfail : (π.toOuterMeasure Goodᶜ).toReal ≤ (inst.maxFeasibleCard : ℝ) * δ by linarith
  let tgtElem : ∀ s : Fin T, (Fin s.1 → StEvoStepRand V) → V :=
    fun s pref ↦ stAdaptiveElem inst O o (stEvoRunPrefix inst augAfterUpdate 0 H s.1 pref)
  let Miss : ℕ → Set (Fin T → StEvoStepRand V) := fun j ↦
    {r | (j + 1) * H ≤ coinCount (fun i ↦ (r i).1) ∧
      ∀ s ∈ phaseIndices (fun i ↦ (r i).1) H j, (r s).2.2 ≠ singleFlip (tgtElem s (prefixOf r s))}
  have hsub : Goodᶜ ⊆ ⋃ j ∈ Finset.range inst.maxFeasibleCard, Miss j := by
    intro r hr
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists] at hnot
    let rT : Fin t → StEvoStepRand V := fun i ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩
    let k := min ((stEvoRunPrefix inst augAfterUpdate 0 H t rT).ω) inst.maxFeasibleCard
    have hk_leK : k ≤ inst.maxFeasibleCard := Nat.min_le_right _ _
    have hω_eq : (stEvoRunPrefix inst augAfterUpdate 0 H t rT).ω =
        coinCount (fun i ↦ (rT i).1) / H :=
      stEvoRunPrefix_ω_eq_div inst augAfterUpdate hHpos t rT
    have hk_count : k * H ≤ coinCount (fun i ↦ (rT i).1) := by
      have h1 : k ≤ coinCount (fun i ↦ (rT i).1) / H := hω_eq ▸ Nat.min_le_left _ _
      exact (Nat.mul_le_mul_right H h1).trans (by rw [mul_comm]; exact Nat.mul_div_le _ _)
    have hcc_le : coinCount (fun i ↦ (rT i).1) ≤ coinCount (fun i ↦ (r i).1) := by
      unfold coinCount
      let emb : Fin t ↪ Fin T :=
        ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩,
          fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub' : (Finset.univ.filter fun i : Fin t ↦ (rT i).1 = true).map emb ⊆
          Finset.univ.filter fun i : Fin T ↦ (r i).1 = true := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      simpa only [Finset.card_map] using Finset.card_le_card hsub'
    have hhits : ∀ j < k, ∃ s ∈ phaseIndices (fun i ↦ (r i).1) H j,
        (r s).2.2 = singleFlip (tgtElem s (prefixOf r s)) := by
      intro j hj
      have hjK : j < inst.maxFeasibleCard := lt_of_lt_of_le hj hk_leK
      have hj_count : (j + 1) * H ≤ coinCount (fun i ↦ (r i).1) :=
        le_trans (Nat.mul_le_mul_right H (Nat.succ_le_of_lt hj)) (hk_count.trans hcc_le)
      have hnotMiss : r ∉ Miss j := hnot j hjK
      have hnotAll : ¬ ∀ s ∈ phaseIndices (fun i ↦ (r i).1) H j,
          (r s).2.2 ≠ singleFlip (tgtElem s (prefixOf r s)) :=
        fun hall ↦ hnotMiss ⟨hj_count, hall⟩
      push Not at hnotAll
      exact hnotAll
    have hinv := stEvo_phase_invariant inst augAfterUpdate hHpos hO ho homax hfO_pos hfo r
      k hk_leK hhits t ht hk_count
    rcases hinv with hwon | ⟨hk_lt, _, _, hbound⟩
    · exact hr (Or.inl hwon)
    · have hω_lt : (stEvoRunPrefix inst augAfterUpdate 0 H t rT).ω < inst.maxFeasibleCard := by
        dsimp only [k] at hk_lt
        by_contra hge
        push Not at hge
        rw [Nat.min_eq_right hge] at hk_lt
        exact lt_irrefl _ hk_lt
      have hk_eq : k = (stEvoRunPrefix inst augAfterUpdate 0 H t rT).ω :=
        Nat.min_eq_left hω_lt.le
      refine hr (Or.inr ⟨hω_lt, ?_⟩)
      have hidxEq : (⟨(stEvoRunPrefix inst augAfterUpdate 0 H t rT).ω,
          Nat.lt_succ_of_lt (lt_of_lt_of_le hω_lt inst.maxFeasibleCard_le_card)⟩ :
          Fin (Fintype.card V + 1)) =
          ⟨k, Nat.lt_succ_of_lt (lt_of_lt_of_le hk_lt inst.maxFeasibleCard_le_card)⟩ := by
        ext; exact hk_eq.symm
      rw [hidxEq]
      exact hbound
  have hunion : π.toOuterMeasure Goodᶜ ≤ ∑ j ∈ Finset.range inst.maxFeasibleCard,
      π.toOuterMeasure (Miss j) :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  have hreal : (π.toOuterMeasure Goodᶜ).toReal ≤
      ∑ j ∈ Finset.range inst.maxFeasibleCard, (π.toOuterMeasure (Miss j)).toReal := by
    have hfin : ∀ j ∈ Finset.range inst.maxFeasibleCard, π.toOuterMeasure (Miss j) ≠ ⊤ :=
      fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    rw [← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hunion
  have hterm : ∀ j ∈ Finset.range inst.maxFeasibleCard, (π.toOuterMeasure (Miss j)).toReal ≤ δ := by
    intro j _
    let Cj : Set (Fin T → Bool) := {coins | (j + 1) * H ≤ coinCount coins}
    let Sj : (Fin T → Bool) → Finset (Fin T) := fun coins ↦ phaseIndices coins H j
    have hle := stEvo_adaptive_miss_le hn p T H hδ hH tgtElem Cj Sj
      (fun coins hc ↦ card_phaseIndices_eq coins hHpos hc)
    have hC_le1 :
        ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)).toOuterMeasure
          Cj).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa only [ENNReal.ofReal_one] using Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
    exact hle.trans (by nlinarith)
  calc
    (π.toOuterMeasure Goodᶜ).toReal
        ≤ ∑ j ∈ Finset.range inst.maxFeasibleCard, (π.toOuterMeasure (Miss j)).toReal := hreal
    _ ≤ ∑ _j ∈ Finset.range inst.maxFeasibleCard, δ := Finset.sum_le_sum hterm
    _ = (inst.maxFeasibleCard : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Master approximation theorem for repaired `st-evo-SMC` (`ℓ₀ = 0`, output over `[0, n]`):
for any `δ > 0`, `0 < H` with `H ≥ e n log(1 / δ)`, and
`T ≥ max(2 H K_β / p, 8 log(1 / δ) / p)`, `stEvoSMCWithH` outputs a feasible `1/2`-approximation
with probability at least `1 - (K_β + 1) * δ` (for either augmentation order `augAfterUpdate`). -/
theorem stEvoSMC_half_approx_with_delta {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (hn : 0 < Fintype.card V)
    {p : I} (hp : 0 < (p : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {H T : ℕ} (hHpos : 0 < H)
    (hH : Real.exp 1 * (Fintype.card V : ℝ) * Real.log (1 / δ) ≤ (H : ℝ))
    (hT1 : 2 * (H : ℝ) * (inst.maxFeasibleCard : ℝ) / (p : ℝ) ≤ (T : ℝ))
    (hT2 : 8 * Real.log (1 / δ) / (p : ℝ) ≤ (T : ℝ))
    {O : Finset V} (hO : inst.IsOptimal O) :
    1 - ((inst.maxFeasibleCard : ℝ) + 1) * δ ≤
      ((stEvoSMCWithH inst augAfterUpdate H hn p T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f O ≤ inst.f X}).toReal := by
  classical
  let π := Cslib.Probability.PMF.pi (fun _ : Fin T ↦ stEvoStepPMF V hn p)
  let πc := Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)
  let outFn : (Fin T → StEvoStepRand V) → Finset V :=
    fun r ↦ (stEvoRunPrefix inst augAfterUpdate 0 H T r).pool.output inst
  have hmap_eq :
      ((stEvoSMCWithH inst augAfterUpdate H hn p T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f O ≤ inst.f X}).toReal =
      (π.toOuterMeasure {r | (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal := by
    unfold stEvoSMCWithH
    rw [toOuterMeasure_map_eq_preimage]
    rfl
  rw [hmap_eq]
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl π
    {r | (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}
  suffices hfail :
      (π.toOuterMeasure {r | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal ≤
        ((inst.maxFeasibleCard : ℝ) + 1) * δ by
    change (π.toOuterMeasure {r | (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal +
      (π.toOuterMeasure {r | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal = 1 at hcompl
    linarith
  rcases eq_or_lt_of_le (inst.f_nonneg O) with hfO0 | hfO_pos
  · have hemp :
        {r : Fin T → StEvoStepRand V | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, ← hfO0, mul_zero]
      exact inst.f_nonneg _
    rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  have hOne : O.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, inst.empty_eq_zero] at hfO_pos
    exact lt_irrefl 0 hfO_pos
  obtain ⟨o, ho, homax⟩ := inst.exists_maxCostElem hOne
  have hK_pos : 1 ≤ inst.maxFeasibleCard :=
    le_trans (Finset.card_pos.mpr hOne) (inst.card_le_maxFeasibleCard hO.feasible)
  let LowCoins : Set (Fin T → StEvoStepRand V) :=
    {r | coinCount (fun i ↦ (r i).1) < H * inst.maxFeasibleCard}
  have hLowCoins_le : (π.toOuterMeasure LowCoins).toReal ≤ δ := by
    have hmap : π.map (fun r i ↦ (r i).1) = πc := by
      have h1 := (Cslib.Probability.PMF.pi_map (fun _ : Fin T ↦ stEvoStepPMF V hn p)
        (fun _ r ↦ r.1)).symm
      have hfst : (stEvoStepPMF V hn p).map Prod.fst = Cslib.Probability.PMF.coin p := by
        unfold stEvoStepPMF
        exact Cslib.Probability.PMF.map_fst_bind_pair _ _
      simpa [π, πc, hfst] using h1
    have heq : (π.toOuterMeasure LowCoins).toReal =
        (πc.toOuterMeasure
          {y | (∑ i : Fin T, if y i then (1 : ℝ) else 0) <
            ((H * inst.maxFeasibleCard : ℕ) : ℝ)}).toReal := by
      rw [← hmap, toOuterMeasure_map_eq_preimage]
      congr 2
      ext r
      simp only [LowCoins, Set.mem_preimage, Set.mem_ofPred_eq, ← coinCount_cast_eq_sum]
      exact Nat.cast_lt.symm
    rw [heq]
    exact lemma6_repaired hp hδ hT1 hT2
  by_cases hfo : (1 / 2 : ℝ) * inst.f O ≤ inst.f {o}
  · -- Subcase 1: `{o}` alone already gives a `1/2`-approximation; hitting `o` in phase 0 wins
    let Miss0 : Set (Fin T → StEvoStepRand V) :=
      {r | H ≤ coinCount (fun i ↦ (r i).1) ∧
        ∀ s ∈ phaseIndices (fun i ↦ (r i).1) H 0, (r s).2.2 ≠ singleFlip o}
    have hsub :
        {r : Fin T → StEvoStepRand V | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)} ⊆
        LowCoins ∪ Miss0 := by
      intro r hr
      by_cases hlow : coinCount (fun i ↦ (r i).1) < H * inst.maxFeasibleCard
      · exact Or.inl hlow
      · right
        push Not at hlow
        have hHle : H ≤ coinCount (fun i ↦ (r i).1) :=
          le_trans (by simpa using Nat.mul_le_mul_left H hK_pos) hlow
        refine ⟨hHle, fun s hs hhit ↦ hr ?_⟩
        have hsCoin : (r s).1 = true := (Finset.mem_filter.mp hs).2.1
        have hsDiv : coinCountBefore (fun i ↦ (r i).1) s / H = 0 :=
          (Finset.mem_filter.mp hs).2.2
        let rPrev : Fin s.1 → StEvoStepRand V := fun i ↦ r ⟨i.1, Nat.lt_trans i.2 s.2⟩
        have hcc_eq : coinCountBefore (fun i ↦ (r i).1) s = coinCount (fun i ↦ (rPrev i).1) := by
          unfold coinCountBefore
          congr 1
          funext i
          exact prefixOf_apply (fun j ↦ (r j).1) s i
        let stPrev := stEvoRunPrefix inst augAfterUpdate 0 H s.1 rPrev
        let stAfter := stEvoRunPrefix inst augAfterUpdate 0 H (s.1 + 1)
          (fun i : Fin (s.1 + 1) ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt s.2)⟩)
        have hω0 : stPrev.ω = 0 := by
          rw [stEvoRunPrefix_ω_eq_div inst augAfterUpdate hHpos, ← hcc_eq]; exact hsDiv
        have hG0 : stPrev.pool.G 0 = ∅ :=
          (stEvoRunPrefix_valid inst augAfterUpdate 0 H s.1 rPrev).G_zero_eq_empty
        have hS_eq : (if (r s).1 then
            if hω : stPrev.ω < Fintype.card V + 1 then stPrev.pool.G ⟨stPrev.ω, hω⟩ else ∅
            else stPrev.pool.select (r s).2.1) = ∅ := by
          have hωlt : stPrev.ω < Fintype.card V + 1 := by omega
          rw [ite_eq_left hsCoin, dite_eq_left hωlt]
          have hidx0 : (⟨stPrev.ω, hωlt⟩ : Fin (Fintype.card V + 1)) = 0 := Fin.ext hω0
          rw [hidx0, hG0]
        have hS'_eq : applyFlip ∅ (r s).2.2 = {o} := by
          rw [hhit]
          exact applyFlip_singleFlip_of_notMem (Finset.notMem_empty o)
        have ho_feas : inst.IsFeasible {o} :=
          inst.isFeasible_subset hO.feasible (Finset.singleton_subset_iff.mpr ho)
        have hfF := (evoUpdate_ge_candidate inst augAfterUpdate stPrev.pool ho_feas).1
        have hpoolAfter : stAfter.pool = evoUpdate inst augAfterUpdate stPrev.pool {o} := by
          change evoUpdate inst augAfterUpdate stPrev.pool
            (applyFlip (if (r s).1 then
              if hω : stPrev.ω < Fintype.card V + 1 then stPrev.pool.G ⟨stPrev.ω, hω⟩ else ∅
              else stPrev.pool.select (r s).2.1) (r s).2.2) = _
          rw [hS_eq, hS'_eq]
        have hwonAfter : (1 / 2 : ℝ) * inst.f O ≤ stAfter.pool.bestVal inst := by
          rw [hpoolAfter]
          exact hfo.trans (hfF.trans
            ((evoUpdate inst augAfterUpdate stPrev.pool {o}).f_F_le_bestVal inst _))
        have hwonT := hwonAfter.trans (stEvoRunPrefix_bestVal_mono inst augAfterUpdate 0 H r
          (Nat.succ_le_of_lt s.2) le_rfl)
        rwa [EvoPool.bestVal_eq_f_output] at hwonT
    have hMiss0_le : (π.toOuterMeasure Miss0).toReal ≤ δ := by
      let C0 : Set (Fin T → Bool) := {coins | H ≤ coinCount coins}
      let S0 : (Fin T → Bool) → Finset (Fin T) := fun coins ↦ phaseIndices coins H 0
      have hle := stEvo_adaptive_miss_le hn p T H hδ hH (fun _ _ ↦ o) C0 S0
        (fun coins hc ↦ card_phaseIndices_eq coins hHpos
          (by simpa only [C0, Set.mem_ofPred_eq, zero_add, one_mul] using hc))
      have hC_le1 : (πc.toOuterMeasure C0).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa only [ENNReal.ofReal_one] using Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
      exact hle.trans (by nlinarith)
    have hunion : (π.toOuterMeasure
        {r | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal ≤
        (π.toOuterMeasure LowCoins).toReal + (π.toOuterMeasure Miss0).toReal :=
      ENNReal.toReal_le_add
        ((MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _))
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    have hK1 : (1 : ℝ) ≤ (inst.maxFeasibleCard : ℝ) := by exact_mod_cast hK_pos
    nlinarith
  · -- Subcase 2: `f({o}) < (1/2) f(O)`, union bound over `LowCoins` and `K_β` phases
    push Not at hfo
    let tgtElem : ∀ s : Fin T, (Fin s.1 → StEvoStepRand V) → V :=
      fun s pref ↦ stAdaptiveElem inst O o (stEvoRunPrefix inst augAfterUpdate 0 H s.1 pref)
    let Miss : ℕ → Set (Fin T → StEvoStepRand V) := fun j ↦
      {r | (j + 1) * H ≤ coinCount (fun i ↦ (r i).1) ∧
        ∀ s ∈ phaseIndices (fun i ↦ (r i).1) H j, (r s).2.2 ≠ singleFlip (tgtElem s (prefixOf r s))}
    have hsub :
        {r : Fin T → StEvoStepRand V | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)} ⊆
        LowCoins ∪ ⋃ j ∈ Finset.range inst.maxFeasibleCard, Miss j := by
      intro r hr
      by_cases hlow : coinCount (fun i ↦ (r i).1) < H * inst.maxFeasibleCard
      · exact Or.inl hlow
      · right
        push Not at hlow
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_range, not_exists] at hnot
        have hhits : ∀ j < inst.maxFeasibleCard, ∃ s ∈ phaseIndices (fun i ↦ (r i).1) H j,
            (r s).2.2 = singleFlip (tgtElem s (prefixOf r s)) := by
          intro j hjK
          have hj_count : (j + 1) * H ≤ coinCount (fun i ↦ (r i).1) :=
            le_trans (Nat.mul_le_mul_right H (Nat.succ_le_of_lt hjK)) (by rwa [mul_comm])
          have hnotAll : ¬ ∀ s ∈ phaseIndices (fun i ↦ (r i).1) H j,
              (r s).2.2 ≠ singleFlip (tgtElem s (prefixOf r s)) :=
            fun hall ↦ hnot j hjK ⟨hj_count, hall⟩
          push Not at hnotAll
          exact hnotAll
        have hinv := stEvo_phase_invariant inst augAfterUpdate hHpos hO.feasible ho homax
          hfO_pos hfo r inst.maxFeasibleCard le_rfl hhits T le_rfl (by rwa [mul_comm])
        rcases hinv with hwon | ⟨hlt, _, _, _⟩
        · rw [EvoPool.bestVal_eq_f_output] at hwon
          exact hr hwon
        · exact lt_irrefl _ hlt
    have hunion_enn :
        π.toOuterMeasure {r | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)} ≤
        π.toOuterMeasure LowCoins +
          ∑ j ∈ Finset.range inst.maxFeasibleCard, π.toOuterMeasure (Miss j) :=
      (MeasureTheory.measure_mono hsub).trans
        ((MeasureTheory.measure_union_le _ _).trans
          (add_le_add le_rfl (MeasureTheory.measure_biUnion_finset_le _ _)))
    have hfin : ∀ j ∈ Finset.range inst.maxFeasibleCard, π.toOuterMeasure (Miss j) ≠ ⊤ :=
      fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have hreal :
        (π.toOuterMeasure {r | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal ≤
        (π.toOuterMeasure LowCoins).toReal +
          ∑ j ∈ Finset.range inst.maxFeasibleCard, (π.toOuterMeasure (Miss j)).toReal := by
      have h1 := ENNReal.toReal_le_add hunion_enn
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (ENNReal.sum_ne_top.mpr hfin)
      rwa [ENNReal.toReal_sum hfin] at h1
    have hterm : ∀ j ∈ Finset.range inst.maxFeasibleCard,
        (π.toOuterMeasure (Miss j)).toReal ≤ δ := by
      intro j _
      let Cj : Set (Fin T → Bool) := {coins | (j + 1) * H ≤ coinCount coins}
      let Sj : (Fin T → Bool) → Finset (Fin T) := fun coins ↦ phaseIndices coins H j
      have hle := stEvo_adaptive_miss_le hn p T H hδ hH tgtElem Cj Sj
        (fun coins hc ↦ card_phaseIndices_eq coins hHpos hc)
      have hC_le1 : (πc.toOuterMeasure Cj).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa only [ENNReal.ofReal_one] using Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
      exact hle.trans (by nlinarith)
    have hsum_le :
        (∑ j ∈ Finset.range inst.maxFeasibleCard, (π.toOuterMeasure (Miss j)).toReal) ≤
        (inst.maxFeasibleCard : ℝ) * δ := by
      calc
        ∑ j ∈ Finset.range inst.maxFeasibleCard, (π.toOuterMeasure (Miss j)).toReal
            ≤ ∑ _j ∈ Finset.range inst.maxFeasibleCard, δ := Finset.sum_le_sum hterm
        _ = (inst.maxFeasibleCard : ℝ) * δ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith

/-- **Repaired Theorem 2, Form A** (`th:bpo`, `main.tex:1060-1063`): using the paper's exact block
length `H = ⌈e n log(1 / ε)⌉` (`ε ∈ (0, 1]`) with `ℓ₀ = 0`, `[0, n]` output, and ceiling-respecting
threshold `T ≥ max(2 H K_β / p, 8 log(1 / ε) / p)`, `st-evo-SMC` achieves a `1/2`-approximation
with probability at least `1 - (K_β + 1) * ε`. -/
theorem stEvoSMC_half_approx_unionBound {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (hn : 0 < Fintype.card V)
    {p : I} (hp : 0 < (p : ℝ)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ}
    (hT1 : 2 * (stEvoBlockLen (Fintype.card V) ε : ℝ) * (inst.maxFeasibleCard : ℝ) / (p : ℝ) ≤
      (T : ℝ))
    (hT2 : 8 * Real.log (1 / ε) / (p : ℝ) ≤ (T : ℝ))
    {O : Finset V} (hO : inst.IsOptimal O) :
    1 - ((inst.maxFeasibleCard : ℝ) + 1) * ε ≤
      ((stEvoSMCWithH inst augAfterUpdate (stEvoBlockLen (Fintype.card V) ε) hn p T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f O ≤ inst.f X}).toReal := by
  rcases lt_or_eq_of_le hε1 with hlt | rfl
  · have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; exact hlt)
    have hHpos : 0 < stEvoBlockLen (Fintype.card V) ε := Nat.ceil_pos.mpr (by positivity)
    exact stEvoSMC_half_approx_with_delta inst augAfterUpdate hn hp hε0 hHpos
      (Nat.le_ceil _) hT1 hT2 hO
  · have hK0 : (0 : ℝ) ≤ (inst.maxFeasibleCard : ℝ) := Nat.cast_nonneg _
    have hnn : (0 : ℝ) ≤ ((stEvoSMCWithH inst augAfterUpdate
        (stEvoBlockLen (Fintype.card V) 1) hn p T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f O ≤ inst.f X}).toReal := ENNReal.toReal_nonneg
    linarith

/-- **Repaired Theorem 2, Form B** (`th:bpo`, `main.tex:1060-1063`): rescaling the per-phase
failure budget to `δ = ε / (K_β + 1)` (`ε ∈ (0, 1]`) — i.e., `H = ⌈e n log((K_β + 1) / ε)⌉` and
`T ≥ max(2 H K_β / p, 8 log((K_β + 1) / ε) / p)` — restores the exact `1 - ε` confidence
guarantee for `st-evo-SMC`. -/
theorem stEvoSMC_half_approx_rescaled {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (hn : 0 < Fintype.card V)
    {p : I} (hp : 0 < (p : ℝ)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ}
    (hT1 : 2 * (stEvoBlockLen (Fintype.card V) (ε / ((inst.maxFeasibleCard : ℝ) + 1)) : ℝ) *
      (inst.maxFeasibleCard : ℝ) / (p : ℝ) ≤ (T : ℝ))
    (hT2 : 8 * Real.log (((inst.maxFeasibleCard : ℝ) + 1) / ε) / (p : ℝ) ≤ (T : ℝ))
    {O : Finset V} (hO : inst.IsOptimal O) :
    1 - ε ≤
      ((stEvoSMCWithH inst augAfterUpdate
          (stEvoBlockLen (Fintype.card V) (ε / ((inst.maxFeasibleCard : ℝ) + 1)))
          hn p T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f O ≤ inst.f X}).toReal := by
  rcases lt_or_eq_of_le hε1 with hlt | rfl
  · set K1 : ℝ := (inst.maxFeasibleCard : ℝ) + 1
    have hK1_pos : 0 < K1 := by positivity
    set δ : ℝ := ε / K1
    have hδ0 : 0 < δ := div_pos hε0 hK1_pos
    have hδ1 : δ < 1 := by
      rw [div_lt_one hK1_pos]
      have hK0 : (0 : ℝ) ≤ (inst.maxFeasibleCard : ℝ) := Nat.cast_nonneg _
      linarith
    have hinv_eq : 1 / δ = K1 / ε := by
      dsimp only [δ]
      rw [one_div, inv_div]
    have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
    have hHpos : 0 < stEvoBlockLen (Fintype.card V) δ := Nat.ceil_pos.mpr (by positivity)
    have hres := stEvoSMC_half_approx_with_delta inst augAfterUpdate hn hp hδ0 hHpos
      (Nat.le_ceil _) hT1 (by rwa [hinv_eq]) hO
    have hmul : ((inst.maxFeasibleCard : ℝ) + 1) * δ = ε := mul_div_cancel₀ ε hK1_pos.ne'
    rw [hmul] at hres
    exact hres
  · rw [sub_self]
    exact ENNReal.toReal_nonneg

/-- Every output in the support of `stEvoSMCWithH` is feasible (`c(X) ≤ β`). -/
theorem stEvoSMCWithH_support_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (H : ℕ)
    (hn : 0 < Fintype.card V) (p : I) (T : ℕ)
    {X : Finset V} (hX : X ∈ (stEvoSMCWithH inst augAfterUpdate H hn p T).support) :
    inst.IsFeasible X := by
  unfold stEvoSMCWithH at hX
  rw [PMF.support_map] at hX
  obtain ⟨r, _, rfl⟩ := hX
  exact EvoPool.isFeasible_output (stEvoRunPrefix_valid inst augAfterUpdate 0 H T r).allFeasible

end Papers.arxiv_2405_05942

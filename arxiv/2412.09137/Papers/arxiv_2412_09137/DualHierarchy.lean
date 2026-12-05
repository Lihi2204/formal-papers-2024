module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Papers.arxiv_2412_09137.DualCluster
import PaperLib.Order.Partition.Mobius
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Dual BBGKY Hierarchy, Theorem 1, and Additive Observables

This module formalizes the dual BBGKY hierarchy generator, its intertwining with
the unreduced two-body generator, global-in-time existence and uniqueness in `C_γ` (**Theorem 1**),
the Cauchy-problem cluster expansion **Criterion**, and simplified expansions for additive-type
and tracer-only reduced observables from Section 2 of V. I. Gerasimenko, *Towards
kinetic equations of open systems of active soft matter* (`arXiv:2412.09137`).

## Main declarations

- `Papers.arxiv_2412_09137.omitEnvCLM`, `Papers.arxiv_2412_09137.dualBBGKYGenerator`,
  `Papers.arxiv_2412_09137.coe_dualBBGKYGenerator_succ_simplified`: coordinate-omission pullback
  and dual BBGKY hierarchy generator.
- `Papers.arxiv_2412_09137.unreducedObsTerm_dualBBGKYGenerator`,
  `Papers.arxiv_2412_09137.reducedObsTerm_twoBodyObsGenerator`: intertwining identities between
  the unreduced two-body generator and `dualBBGKYGenerator`.
- `Papers.arxiv_2412_09137.hasDerivAt_evolveReducedSector`,
  `Papers.arxiv_2412_09137.eq_evolveReducedSector_of_hasDerivWithinAt`,
  `Papers.arxiv_2412_09137.theorem1_dualBBGKY_cauchy_solution`: classical solution and
  uniqueness for the dual BBGKY Cauchy problem on `[0, ∞)` (**Theorem 1**, `main.tex:501-507`).
- `Papers.arxiv_2412_09137.criterion_dualBBGKY_unreduced_iff`,
  `Papers.arxiv_2412_09137.criterion_dualBBGKY_clusterExpansion_iff`,
  `Papers.arxiv_2412_09137.criterion_dualBBGKY_solution_iff`,
  `Papers.arxiv_2412_09137.criterion_dualBBGKY_empty_eq_obsCumulant`: Cauchy-problem cluster
  expansion **Criterion** (`main.tex:479-493`).
- `Papers.arxiv_2412_09137.additiveReducedObservable`,
  `Papers.arxiv_2412_09137.unreducedObsTerm_additiveReducedObservable`,
  `Papers.arxiv_2412_09137.evolveReducedSector_additiveReducedObservable`,
  `Papers.arxiv_2412_09137.tracerOnlyReducedObservable`: additive-type and tracer-only reduced
  observables (`\label{af}`, `main.tex:509-518`).

## Source correspondence

Corresponds to Section 2 of V. I. Gerasimenko, *Towards kinetic equations of open systems of
active soft matter*, `arXiv:2412.09137` (`main.tex`, lines
399–529):
- Dual BBGKY hierarchy `\label{dh}`, `\label{dhi}` (`main.tex:402-415`): `omitEnvCLM`,
  `dualBBGKYGenerator`, `unreducedObsTerm_dualBBGKYGenerator`,
  `reducedObsTerm_twoBodyObsGenerator`.
- Criterion (`main.tex:479-493`) & Theorem 1 (`main.tex:501-507`):
  `hasDerivAt_evolveReducedSector`, `eq_evolveReducedSector_of_hasDerivWithinAt`,
  `theorem1_dualBBGKY_cauchy_solution`, `criterion_dualBBGKY_unreduced_iff`,
  `criterion_dualBBGKY_clusterExpansion_iff`, `criterion_dualBBGKY_solution_iff`,
  `criterion_dualBBGKY_empty_eq_obsCumulant`.
- Additive-type observables `\label{af}` (`main.tex:509-518`): `additiveReducedObservable`,
  `unreducedObsTerm_additiveReducedObservable`, `evolveReducedSector_additiveReducedObservable`,
  `tracerOnlyReducedObservable`.

## Formalization Notes

- Section 2 (`main.tex:509-511`) prints `B^{(1)}(0) = (0, O_{1+0}(u), O_{0+1}(u_1), 0, ...)`
  with a spurious leading `0` conflicting with sector indexing `B = (B_{1+0}, B_{1+1}, ...)`
  (`main.tex:373-374`), and `\label{avmar-11}`. See `README.md#formalization-notes`
  and
  `Papers.arxiv_2412_09137.erratum_additive_leading_zero`.
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

/-! ### Dual BBGKY Hierarchy, Theorem 1, and Additive Observables -/

section DualBBGKYHierarchy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private lemma clm_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Finset ι) (T : ι → E →L[ℝ] F) (v : E) :
    (∑ i ∈ S, T i) v = ∑ i ∈ S, T i v :=
  map_sum (ContinuousLinearMap.apply ℝ F v) T S

private lemma eval_sum_bbm {X ι : Type*} [MeasurableSpace X] (S : Finset ι)
    (f : ι → BoundedBorelMap X ℝ) (x : X) : (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  simpa only [BoundedBorelMap.evalCLM_apply] using map_sum (BoundedBorelMap.evalCLM x) f S

private lemma liftEnvSubsetCLM_cast_apply {s m : ℕ} (M : Finset (Fin s)) (hm : #M = m)
    (g : BoundedBorelMap (Config Ω m) ℝ) (x : Config Ω s) :
    liftEnvSubsetCLM M (hm.symm ▸ g) x = g (hm ▸ restrictEnv M x) := by
  cases hm; simp

omit [MeasurableSpace Ω] in
private lemma eq_rec_restrictEnv {s m : ℕ} (M : Finset (Fin s)) (hm : #M = m) (x : Config Ω s) :
    (hm ▸ restrictEnv M x) = (x.1, fun i : Fin m ↦ x.2 (M.orderEmbOfFin hm i)) := by
  cases hm; simp [restrictEnv_apply]

private lemma apply_sector_eq {F : ∀ n, ObservableSector Ω n} {a b : ℕ} (hab : a = b)
    (y : Config Ω a) : (F a).1 y = (F b).1 (hab ▸ y) := by
  subst hab; rfl

private lemma eval_zero_sector (F : ∀ n, ObservableSector Ω n) {m : ℕ} (hm : m = 0)
    (y : Config Ω m) (z : Config Ω 0) (hy : y.1 = z.1) : (F m).1 y = (F 0).1 z := by
  subst hm; exact congrArg (F 0).1 (Prod.ext hy (funext fun i ↦ Fin.elim0 i))

/-- Continuous linear pullback sending a bounded Borel observable on `Config Ω s` to
`Config Ω (s + 1)` by omitting environment coordinate `j : Fin (s + 1)`. -/
def omitEnvCLM {s : ℕ} (j : Fin (s + 1)) :
    BoundedBorelMap (Config Ω s) ℝ →L[ℝ] BoundedBorelMap (Config Ω (s + 1)) ℝ :=
  BoundedBorelMap.compL (omitEnv j) (measurable_omitEnv j)

/-- Unfolding identity for `omitEnvCLM`. -/
theorem omitEnvCLM_def {s : ℕ} (j : Fin (s + 1)) :
    omitEnvCLM (Ω := Ω) j = BoundedBorelMap.compL (omitEnv j) (measurable_omitEnv j) := by
  unfold omitEnvCLM; rfl

@[simp] theorem omitEnvCLM_apply {s : ℕ} (j : Fin (s + 1))
    (g : BoundedBorelMap (Config Ω s) ℝ) (x : Config Ω (s + 1)) :
    omitEnvCLM j g x = g (omitEnv j x) := by
  unfold omitEnvCLM; simp

/-- The two-body environment collision operator `obsEnv2Op sys j₁ j₂` annihilates any observable
lifted via `omitEnvCLM j₁`, so the `i = j₁` term in `\label{dh}` vanishes identically. -/
@[simp] theorem obsEnv2Op_omitEnvCLM_self (sys : TwoBodyOpenSystem Ω μ) {s : ℕ}
    (j₁ j₂ : Fin (s + 1)) (g : BoundedBorelMap (Config Ω s) ℝ) :
    obsEnv2Op sys j₁ j₂ (omitEnvCLM j₁ g) = 0 := by
  ext x
  have hupd : ∀ v : Ω, omitEnv j₁ (x.1, Function.update x.2 j₁ v) = omitEnv j₁ x := fun v ↦ by
    simp only [omitEnv_apply]
    exact congrArg (Prod.mk x.1) (funext fun r ↦
      Function.update_of_ne (Fin.succAbove_ne j₁ r) v x.2)
  simp only [obsEnv2Op_apply, omitEnvCLM_apply, BoundedBorelMap.zero_apply, hupd,
    integral_mul_const, sys.integral_kernelEnv2, one_mul, sub_self, mul_zero]

omit [MeasurableSpace Ω] in
private lemma omitEnv_permuteEnv_eval {s : ℕ} (σ : Equiv.Perm (Fin (s + 1))) (j : Fin (s + 1))
    {g : Config Ω s → ℝ} (hg : IsEnvSymmetric g) (x : Config Ω (s + 1)) :
    g (omitEnv j (permuteEnv σ x)) = g (omitEnv (σ j) x) := by
  have hs2 : #(Finset.univ.erase (σ j) : Finset (Fin (s + 1))) = s := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (σ j)), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  let e : Fin s ↪ Fin (s + 1) := j.succAboveEmb.trans σ.toEmbedding
  have he : Finset.univ.map e = Finset.univ.erase (σ j) := by
    rw [← Finset.map_map, show Finset.univ.map j.succAboveEmb = Finset.univ.erase j by
      ext k; simp [Fin.exists_succAbove_eq_iff]]
    ext k; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Equiv.coe_toEmbedding]
    refine ⟨?_, fun hk ↦ ⟨σ.symm k, fun h ↦ hk (σ.symm_apply_eq.1 h), by simp⟩⟩
    rintro ⟨a, ha, rfl⟩; exact fun h ↦ ha (σ.injective h)
  calc g (omitEnv j (permuteEnv σ x))
      = g (x.1, fun r ↦ x.2 (e r)) := by simp [omitEnv_apply, permuteEnv_apply, e]
    _ = g (hs2 ▸ restrictEnv (Finset.univ.erase (σ j)) x) :=
        hg.eval_emb_eq_cast_restrictEnv e he hs2 x
    _ = g (omitEnv (σ j) x) := (hg.omitEnv_eq_restrictEnv_erase (σ j) hs2 x).symm

omit [MeasurableSpace Ω] in
private lemma permuteEnv_update_local {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config Ω n)
    (i : Fin n) (v : Ω) :
    (x.1, Function.update (permuteEnv σ x).2 i v) =
      permuteEnv σ (x.1, Function.update x.2 (σ i) v) := by
  ext j; · simp [permuteEnv_apply]
  · simp only [permuteEnv_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Function.update_of_ne (σ.injective.ne hji)]

private lemma obsEnv2Op_sum_pair (sys : TwoBodyOpenSystem Ω μ) {s : ℕ}
    (j₁ j₂ : Fin (s + 1)) (hjne : j₂ ≠ j₁) (g : BoundedBorelMap (Config Ω s) ℝ) :
    (∑ i ∈ ({j₁, j₂} : Finset (Fin (s + 1))), obsEnv2Op sys j₁ j₂ (omitEnvCLM i g)) =
      obsEnv2Op sys j₁ j₂ (omitEnvCLM j₂ g) := by
  rw [Finset.sum_pair hjne.symm, obsEnv2Op_omitEnvCLM_self, zero_add]

private lemma isEnvSymmetric_dualBBGKY_succ (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (B : ∀ n, ObservableSector Ω n) (s : ℕ) :
    (twoBodyObsGenerator sys ε (s + 1) (B (s + 1))).1 +
        ε • ∑ j : Fin (s + 1), obsIntOp sys j (omitEnvCLM j (B s).1) +
        ∑ j₁ : Fin (s + 1), ∑ j₂ ∈ Finset.univ.erase j₁,
          ∑ i ∈ ({j₁, j₂} : Finset (Fin (s + 1))), obsEnv2Op sys j₁ j₂ (omitEnvCLM i (B s).1) ∈
      observableSectorSubmodule Ω (s + 1) := by
  rw [mem_observableSectorSubmodule, isEnvSymmetric_iff]; intro σ x
  simp only [BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, eval_sum_bbm, smul_eq_mul]
  have h1 : (twoBodyObsGenerator sys ε (s + 1) (B (s + 1))).1 (permuteEnv σ x) =
      (twoBodyObsGenerator sys ε (s + 1) (B (s + 1))).1 x :=
    (isEnvSymmetric_iff _).1 ((twoBodyObsGenerator sys ε (s + 1) (B (s + 1))).isEnvSymmetric) σ x
  have h2 : (∑ j : Fin (s + 1), obsIntOp sys j (omitEnvCLM j (B s).1) (permuteEnv σ x)) =
      ∑ j : Fin (s + 1), obsIntOp sys j (omitEnvCLM j (B s).1) x := by
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [obsIntOp_apply, omitEnvCLM_apply]
    have hinv : ∀ v : Ω, (B s).1 (omitEnv j (v, (permuteEnv σ x).2)) =
        (B s).1 (omitEnv (σ j) (v, x.2)) := fun v ↦ by
      rw [show ((v, (permuteEnv σ x).2) : Config Ω (s + 1)) = permuteEnv σ (v, x.2) by
        simp [permuteEnv_apply]]
      exact omitEnv_permuteEnv_eval σ j (B s).isEnvSymmetric (v, x.2)
    have h1' : (permuteEnv σ x).1 = x.1 := by rw [permuteEnv_apply]
    have h2' : (permuteEnv σ x).2 j = x.2 (σ j) := by rw [permuteEnv_apply]
    rw [h1', h2', omitEnv_permuteEnv_eval σ j (B s).isEnvSymmetric x]; simp_rw [hinv]
  have h3_eq : (∑ j₁ : Fin (s + 1), ∑ j₂ ∈ Finset.univ.erase j₁,
        (∑ i ∈ ({j₁, j₂} : Finset (Fin (s + 1))),
          obsEnv2Op sys j₁ j₂ (omitEnvCLM i (B s).1)) (permuteEnv σ x)) =
      ∑ j₁ : Fin (s + 1), ∑ j₂ ∈ Finset.univ.erase j₁,
        (∑ i ∈ ({j₁, j₂} : Finset (Fin (s + 1))),
          obsEnv2Op sys j₁ j₂ (omitEnvCLM i (B s).1)) x := by
    have hsimp : ∀ y : Config Ω (s + 1),
        (∑ j₁ : Fin (s + 1), ∑ j₂ ∈ Finset.univ.erase j₁,
          (∑ i ∈ ({j₁, j₂} : Finset (Fin (s + 1))),
            obsEnv2Op sys j₁ j₂ (omitEnvCLM i (B s).1)) y) =
          ∑ j₁ : Fin (s + 1), ∑ j₂ ∈ Finset.univ.erase j₁,
            obsEnv2Op sys j₁ j₂ (omitEnvCLM j₂ (B s).1) y := fun y ↦
      Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ hj₂ ↦ by
        rw [obsEnv2Op_sum_pair sys j₁ j₂ (Finset.mem_erase.1 hj₂).1 (B s).1]
    rw [hsimp (permuteEnv σ x), hsimp x]
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_nbij' (fun j₂ ↦ σ j₂) (fun k₂ ↦ σ.symm k₂)
      (fun _ hj₂ ↦ Finset.mem_erase.2
        ⟨fun h ↦ (Finset.mem_erase.1 hj₂).1 (σ.injective h), Finset.mem_univ _⟩)
      (fun _ hk₂ ↦ Finset.mem_erase.2
        ⟨fun h ↦ (Finset.mem_erase.1 hk₂).1 (σ.symm.injective (by simpa using h)),
          Finset.mem_univ _⟩)
      (fun _ _ ↦ σ.symm_apply_apply _) (fun _ _ ↦ σ.apply_symm_apply _) fun j₂ _ ↦ by
        simp only [obsEnv2Op_apply, omitEnvCLM_apply]
        have hupd : ∀ v : Ω, (B s).1 (omitEnv j₂ ((permuteEnv σ x).1,
              Function.update (permuteEnv σ x).2 j₁ v)) =
            (B s).1 (omitEnv (σ j₂) (x.1, Function.update x.2 (σ j₁) v)) := fun v ↦ by
          rw [show (permuteEnv σ x).1 = x.1 by rw [permuteEnv_apply],
            permuteEnv_update_local σ x j₁ v]
          exact omitEnv_permuteEnv_eval σ j₂ (B s).isEnvSymmetric
            (x.1, Function.update x.2 (σ j₁) v)
        rw [show (permuteEnv σ x).2 j₁ = x.2 (σ j₁) by rw [permuteEnv_apply],
          show (permuteEnv σ x).2 j₂ = x.2 (σ j₂) by rw [permuteEnv_apply],
          omitEnv_permuteEnv_eval σ j₂ (B s).isEnvSymmetric x]; simp_rw [hupd]
  simp only [eval_sum_bbm] at h3_eq
  rw [h1, h2, h3_eq]

/-- Dual BBGKY hierarchy generator acting on a reduced observable sequence `B` at sector `s`
(`\label{dh}`, `main.tex:402-410`). -/
def dualBBGKYGenerator (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (B : ∀ n, ObservableSector Ω n) :
    ∀ s : ℕ, ObservableSector Ω s
  | 0 => twoBodyObsGenerator sys ε 0 (B 0)
  | s + 1 =>
    ⟨(twoBodyObsGenerator sys ε (s + 1) (B (s + 1))).1 +
        ε • ∑ j : Fin (s + 1), obsIntOp sys j (omitEnvCLM j (B s).1) +
        ∑ j₁ : Fin (s + 1), ∑ j₂ ∈ Finset.univ.erase j₁,
          ∑ i ∈ ({j₁, j₂} : Finset (Fin (s + 1))), obsEnv2Op sys j₁ j₂ (omitEnvCLM i (B s).1),
      isEnvSymmetric_dualBBGKY_succ sys ε B s⟩

@[simp] theorem dualBBGKYGenerator_zero (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (B : ∀ n, ObservableSector Ω n) :
    dualBBGKYGenerator sys ε B 0 = twoBodyObsGenerator sys ε 0 (B 0) := by
  unfold dualBBGKYGenerator; rfl

@[simp] theorem coe_dualBBGKYGenerator_succ (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (B : ∀ n, ObservableSector Ω n) (s : ℕ) :
    (dualBBGKYGenerator sys ε B (s + 1)).1 =
      (twoBodyObsGenerator sys ε (s + 1) (B (s + 1))).1 +
        ε • ∑ j : Fin (s + 1), obsIntOp sys j (omitEnvCLM j (B s).1) +
        ∑ j₁ : Fin (s + 1), ∑ j₂ ∈ Finset.univ.erase j₁,
          ∑ i ∈ ({j₁, j₂} : Finset (Fin (s + 1))),
            obsEnv2Op sys j₁ j₂ (omitEnvCLM i (B s).1) := by
  unfold dualBBGKYGenerator; rfl

/-- Simplified `(s + 1)`-sector expression of `dualBBGKYGenerator` dropping the identically
vanishing `i = j₁` collision pullback terms. -/
theorem coe_dualBBGKYGenerator_succ_simplified (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (B : ∀ n, ObservableSector Ω n) (s : ℕ) :
    (dualBBGKYGenerator sys ε B (s + 1)).1 =
      (twoBodyObsGenerator sys ε (s + 1) (B (s + 1))).1 +
        ε • ∑ j : Fin (s + 1), obsIntOp sys j (omitEnvCLM j (B s).1) +
        ∑ j₁ : Fin (s + 1), ∑ j₂ ∈ Finset.univ.erase j₁,
          obsEnv2Op sys j₁ j₂ (omitEnvCLM j₂ (B s).1) := by
  rw [coe_dualBBGKYGenerator_succ]
  congr 1
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ hj₂ ↦
    obsEnv2Op_sum_pair sys j₁ j₂ (Finset.mem_erase.1 hj₂).1 (B s).1

private lemma obsEnv1Op_liftEnvSubsetCLM_eq_zero (sys : TwoBodyOpenSystem Ω μ) {s : ℕ}
    {K : Finset (Fin s)} {i : Fin s} (hi : i ∉ K) (g : BoundedBorelMap (Config Ω #K) ℝ) :
    obsEnv1Op sys i (liftEnvSubsetCLM K g) = 0 := by
  ext x
  simp only [obsEnv1Op_apply, liftEnvSubsetCLM_update_outside K g hi x, integral_mul_const,
    sys.integral_kernelEnv1, one_mul, sub_self, mul_zero, BoundedBorelMap.zero_apply]

private lemma obsEnv2Op_liftEnvSubsetCLM_fst_notMem (sys : TwoBodyOpenSystem Ω μ) {s : ℕ}
    {K : Finset (Fin s)} {i₁ i₂ : Fin s} (hi₁ : i₁ ∉ K)
    (g : BoundedBorelMap (Config Ω #K) ℝ) :
    obsEnv2Op sys i₁ i₂ (liftEnvSubsetCLM K g) = 0 := by
  ext x
  simp only [obsEnv2Op_apply, liftEnvSubsetCLM_update_outside K g hi₁ x, integral_mul_const,
    sys.integral_kernelEnv2, one_mul, sub_self, mul_zero, BoundedBorelMap.zero_apply]

private lemma liftEnvSubsetCLM_obsTracerOp (sys : TwoBodyOpenSystem Ω μ) {s : ℕ}
    (K : Finset (Fin s)) (g : BoundedBorelMap (Config Ω #K) ℝ) :
    liftEnvSubsetCLM K (obsTracerOp (n := #K) sys g) =
      obsTracerOp (n := s) sys (liftEnvSubsetCLM K g) := by
  ext x; simp [obsTracerOp_apply, liftEnvSubsetCLM_apply, restrictEnv_apply]

private lemma liftEnvSubsetCLM_obsIntOp (sys : TwoBodyOpenSystem Ω μ) {s : ℕ}
    (K : Finset (Fin s)) (r : Fin #K) (g : BoundedBorelMap (Config Ω #K) ℝ) :
    liftEnvSubsetCLM K (obsIntOp (n := #K) sys r g) =
      obsIntOp (n := s) sys (K.orderEmbOfFin rfl r) (liftEnvSubsetCLM K g) := by
  ext x; simp [obsIntOp_apply, liftEnvSubsetCLM_apply, restrictEnv_apply]

omit [MeasurableSpace Ω] in
private lemma update_restrictEnv_emb {s : ℕ} (K : Finset (Fin s)) (r : Fin #K)
    (x : Config Ω s) (v : Ω) :
    restrictEnv K (x.1, Function.update x.2 (K.orderEmbOfFin rfl r) v) =
      ((restrictEnv K x).1, Function.update (restrictEnv K x).2 r v) := by
  ext i; · simp [restrictEnv_apply]
  · simp only [restrictEnv_apply]
    by_cases hir : i = r
    · subst hir; simp
    · rw [Function.update_of_ne hir,
        Function.update_of_ne ((K.orderEmbOfFin rfl).injective.ne hir)]

private lemma liftEnvSubsetCLM_obsEnv1Op (sys : TwoBodyOpenSystem Ω μ) {s : ℕ}
    (K : Finset (Fin s)) (r : Fin #K) (g : BoundedBorelMap (Config Ω #K) ℝ) :
    liftEnvSubsetCLM K (obsEnv1Op (n := #K) sys r g) =
      obsEnv1Op (n := s) sys (K.orderEmbOfFin rfl r) (liftEnvSubsetCLM K g) := by
  ext x; simp only [obsEnv1Op_apply, liftEnvSubsetCLM_apply, update_restrictEnv_emb]
  simp [restrictEnv_apply]

private lemma liftEnvSubsetCLM_obsEnv2Op (sys : TwoBodyOpenSystem Ω μ) {s : ℕ}
    (K : Finset (Fin s)) (r₁ r₂ : Fin #K) (g : BoundedBorelMap (Config Ω #K) ℝ) :
    liftEnvSubsetCLM K (obsEnv2Op (n := #K) sys r₁ r₂ g) =
      obsEnv2Op (n := s) sys (K.orderEmbOfFin rfl r₁) (K.orderEmbOfFin rfl r₂)
        (liftEnvSubsetCLM K g) := by
  ext x; simp only [obsEnv2Op_apply, liftEnvSubsetCLM_apply, update_restrictEnv_emb]
  simp [restrictEnv_apply]

private lemma sum_univ_orderEmb {s m : ℕ} (K : Finset (Fin s)) (hm : #K = m)
    (f : Fin s → BoundedBorelMap (Config Ω s) ℝ) :
    (∑ r : Fin m, f (K.orderEmbOfFin hm r)) = ∑ i ∈ K, f i := by
  have heK : Finset.univ.map (K.orderEmbOfFin hm).toEmbedding = K :=
    Finset.map_orderEmbOfFin_univ K hm
  simpa only [Finset.sum_map, RelEmbedding.coe_toEmbedding] using
    congrArg (fun S ↦ ∑ i ∈ S, f i) heK

private lemma sum_univ_erase_orderEmb {s m : ℕ} (K : Finset (Fin s)) (hm : #K = m)
    (f : Fin s → Fin s → BoundedBorelMap (Config Ω s) ℝ) :
    (∑ r₁ : Fin m, ∑ r₂ ∈ Finset.univ.erase r₁,
        f (K.orderEmbOfFin hm r₁) (K.orderEmbOfFin hm r₂)) =
      ∑ i₁ ∈ K, ∑ i₂ ∈ K.erase i₁, f i₁ i₂ := by
  let e := (K.orderEmbOfFin hm).toEmbedding
  have heK : Finset.univ.map e = K := Finset.map_orderEmbOfFin_univ K hm
  calc (∑ r₁ : Fin m, ∑ r₂ ∈ Finset.univ.erase r₁, f (e r₁) (e r₂))
      = ∑ r₁ : Fin m, ∑ i₂ ∈ (Finset.univ.erase r₁).map e, f (e r₁) i₂ :=
        Finset.sum_congr rfl fun r₁ _ ↦ (Finset.sum_map _ e (f (e r₁))).symm
    _ = ∑ r₁ : Fin m, ∑ i₂ ∈ K.erase (e r₁), f (e r₁) i₂ :=
        Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr
          (by ext j; simp [← Finset.ext_iff.1 heK]) fun _ _ ↦ rfl
    _ = ∑ i₁ ∈ Finset.univ.map e, ∑ i₂ ∈ K.erase i₁, f i₁ i₂ :=
        (Finset.sum_map Finset.univ e fun i₁ ↦ ∑ i₂ ∈ K.erase i₁, f i₁ i₂).symm
    _ = ∑ i₁ ∈ K, ∑ i₂ ∈ K.erase i₁, f i₁ i₂ := by rw [heK]

private lemma liftEnvSubsetCLM_twoBodyObsGenerator (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    {s : ℕ} (K : Finset (Fin s)) (b : ObservableSector Ω #K) :
    liftEnvSubsetCLM K (twoBodyObsGenerator sys ε #K b).1 =
      obsSubsetGenerator sys ε true K (liftEnvSubsetCLM K b.1) := by
  rw [coe_twoBodyObsGenerator_apply, obsSubsetGenerator_def, obsSubsetGenerator_def]
  simp only [↓reduceIte, add_apply, smul_apply, clm_sum_apply, map_add, map_smul, map_sum,
    liftEnvSubsetCLM_obsTracerOp, liftEnvSubsetCLM_obsIntOp, liftEnvSubsetCLM_obsEnv1Op,
    liftEnvSubsetCLM_obsEnv2Op]
  rw [sum_univ_orderEmb K rfl (fun i ↦ obsIntOp sys i (liftEnvSubsetCLM K b.1)),
    sum_univ_orderEmb K rfl (fun i ↦ obsEnv1Op sys i (liftEnvSubsetCLM K b.1)),
    sum_univ_erase_orderEmb K rfl (fun i₁ i₂ ↦ obsEnv2Op sys i₁ i₂ (liftEnvSubsetCLM K b.1))]

private lemma liftEnvSubsetCLM_omit_erase {s : ℕ} (B : ∀ n, ObservableSector Ω n)
    (M : Finset (Fin s)) {k : ℕ} (hk : #M = k + 1) (r : Fin (k + 1)) :
    liftEnvSubsetCLM M (hk.symm ▸ omitEnvCLM r (B k).1) =
      liftEnvSubsetCLM (M.erase (M.orderEmbOfFin hk r))
        (B #(M.erase (M.orderEmbOfFin hk r))).1 := by
  let emb : Fin k ↪ Fin s := r.succAboveEmb.trans (M.orderEmbOfFin hk).toEmbedding
  have hemb : Finset.univ.map emb = M.erase (M.orderEmbOfFin hk r) := by
    have he := Finset.map_orderEmbOfFin_univ M hk
    rw [← Finset.map_map]; ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase,
      RelEmbedding.coe_toEmbedding]
    refine ⟨?_, fun ⟨hne, haM⟩ ↦ ?_⟩
    · rintro ⟨a₁, ⟨q, rfl⟩, rfl⟩
      exact ⟨(M.orderEmbOfFin hk).injective.ne (Fin.succAbove_ne r q),
        Finset.orderEmbOfFin_mem M hk _⟩
    · rcases Finset.mem_map.1 ((Finset.ext_iff.1 he a).2 haM) with ⟨t, _, rfl⟩
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq (y := r) fun h ↦ hne (congrArg _ h)
      exact ⟨r.succAbove q, ⟨q, rfl⟩, rfl⟩
  have hcard : #(M.erase (M.orderEmbOfFin hk r)) = k := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem M hk r), hk, Nat.add_sub_cancel]
  ext x; rw [liftEnvSubsetCLM_cast_apply M hk, omitEnvCLM_apply, liftEnvSubsetCLM_apply]
  rw [eq_rec_restrictEnv M hk x,
    show omitEnv r (x.1, fun i ↦ x.2 (M.orderEmbOfFin hk i)) = (x.1, fun i ↦ x.2 (emb i)) by
      simp [omitEnv_apply, emb],
    (B k).isEnvSymmetric.eval_emb_eq_cast_restrictEnv emb hemb hcard x,
    ← apply_sector_eq hcard (restrictEnv (M.erase (M.orderEmbOfFin hk r)) x)]

private lemma liftEnvSubsetCLM_dualBBGKY_succ_split (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (B : ∀ n, ObservableSector Ω n) {s : ℕ} (M : Finset (Fin (s + 1))) {k : ℕ} (hk : #M = k + 1) :
    liftEnvSubsetCLM M (dualBBGKYGenerator sys ε B #M).1 =
      liftEnvSubsetCLM M (twoBodyObsGenerator sys ε #M (B #M)).1 +
        ε • ∑ i ∈ M, obsIntOp sys i (liftEnvSubsetCLM (M.erase i) (B #(M.erase i)).1) +
        ∑ i₁ ∈ M, ∑ i₂ ∈ M.erase i₁, obsEnv2Op sys i₁ i₂
          (liftEnvSubsetCLM (M.erase i₂) (B #(M.erase i₂)).1) := by
  have hcast_gen : ∀ (F : ∀ n, ObservableSector Ω n) {a b : ℕ} (hab : a = b),
      (F a).1 = hab.symm ▸ (F b).1 := fun F {a b} hab ↦ by subst hab; rfl
  rw [hcast_gen (dualBBGKYGenerator sys ε B) hk,
    hcast_gen (fun m ↦ twoBodyObsGenerator sys ε m (B m)) hk]
  have hstep : liftEnvSubsetCLM M (hk.symm ▸ (dualBBGKYGenerator sys ε B (k + 1)).1) =
      liftEnvSubsetCLM M (hk.symm ▸ (twoBodyObsGenerator sys ε (k + 1) (B (k + 1))).1) +
        ε • ∑ r : Fin (k + 1), obsIntOp sys (M.orderEmbOfFin hk r)
          (liftEnvSubsetCLM (M.erase (M.orderEmbOfFin hk r))
            (B #(M.erase (M.orderEmbOfFin hk r))).1) +
        ∑ r₁ : Fin (k + 1), ∑ r₂ ∈ Finset.univ.erase r₁,
          obsEnv2Op sys (M.orderEmbOfFin hk r₁) (M.orderEmbOfFin hk r₂)
            (liftEnvSubsetCLM (M.erase (M.orderEmbOfFin hk r₂))
              (B #(M.erase (M.orderEmbOfFin hk r₂))).1) := by
    ext x
    rw [liftEnvSubsetCLM_cast_apply M hk, coe_dualBBGKYGenerator_succ_simplified]
    simp only [BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, eval_sum_bbm, smul_eq_mul]
    rw [liftEnvSubsetCLM_cast_apply M hk]
    have hpt_int : ∀ r : Fin (k + 1),
        obsIntOp sys r (omitEnvCLM r (B k).1) (hk ▸ restrictEnv M x) =
          obsIntOp sys (M.orderEmbOfFin hk r)
            (liftEnvSubsetCLM (M.erase (M.orderEmbOfFin hk r))
              (B #(M.erase (M.orderEmbOfFin hk r))).1) x := fun r ↦ by
      rw [← liftEnvSubsetCLM_omit_erase B M hk r]
      have hcast_int : ∀ {m : ℕ} (hm : #M = m) (r₀ : Fin m)
          (g : BoundedBorelMap (Config Ω m) ℝ),
          obsIntOp sys r₀ g (hm ▸ restrictEnv M x) =
            obsIntOp sys (M.orderEmbOfFin hm r₀) (liftEnvSubsetCLM M (hm.symm ▸ g)) x := by
        intro m hm r₀ g; cases hm
        rw [← liftEnvSubsetCLM_apply (K := M) (obsIntOp sys r₀ g) x]
        exact DFunLike.congr_fun (liftEnvSubsetCLM_obsIntOp sys M r₀ g) x
      exact hcast_int hk r (omitEnvCLM r (B k).1)
    have hpt_env2 : ∀ r₁ : Fin (k + 1),
        (∑ r₂ ∈ Finset.univ.erase r₁,
          obsEnv2Op sys r₁ r₂ (omitEnvCLM r₂ (B k).1) (hk ▸ restrictEnv M x)) =
          ∑ r₂ ∈ Finset.univ.erase r₁,
            obsEnv2Op sys (M.orderEmbOfFin hk r₁) (M.orderEmbOfFin hk r₂)
              (liftEnvSubsetCLM (M.erase (M.orderEmbOfFin hk r₂))
                (B #(M.erase (M.orderEmbOfFin hk r₂))).1) x := fun r₁ ↦
      Finset.sum_congr rfl fun r₂ _ ↦ by
        rw [← liftEnvSubsetCLM_omit_erase B M hk r₂]
        have hcast_e2 : ∀ {m : ℕ} (hm : #M = m) (r₁' r₂' : Fin m)
            (g : BoundedBorelMap (Config Ω m) ℝ),
            obsEnv2Op sys r₁' r₂' g (hm ▸ restrictEnv M x) =
              obsEnv2Op sys (M.orderEmbOfFin hm r₁') (M.orderEmbOfFin hm r₂')
                (liftEnvSubsetCLM M (hm.symm ▸ g)) x := by
          intro m hm r₁' r₂' g; cases hm
          rw [← liftEnvSubsetCLM_apply (K := M) (obsEnv2Op sys r₁' r₂' g) x]
          exact DFunLike.congr_fun (liftEnvSubsetCLM_obsEnv2Op sys M r₁' r₂' g) x
        exact hcast_e2 hk r₁ r₂ (omitEnvCLM r₂ (B k).1)
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) rfl (congrArg (ε * ·) (Finset.sum_congr rfl fun r _ ↦ hpt_int r)))
      (Finset.sum_congr rfl fun r₁ _ ↦ hpt_env2 r₁)
  rw [hstep,
    sum_univ_orderEmb M hk
      (fun i ↦ obsIntOp sys i (liftEnvSubsetCLM (M.erase i) (B #(M.erase i)).1)),
    sum_univ_erase_orderEmb M hk
      (fun i₁ i₂ ↦ obsEnv2Op sys i₁ i₂ (liftEnvSubsetCLM (M.erase i₂) (B #(M.erase i₂)).1))]

private lemma coe_unreducedObsTerm (B : ∀ n, ObservableSector Ω n) (s : ℕ) :
    (unreducedObsTerm B s).1 = ∑ L : Finset (Fin s), liftEnvSubsetCLM L (B #L).1 := by
  ext x; rw [unreducedObsTerm_apply, eval_sum_bbm]; simp only [liftEnvSubsetCLM_apply]

private lemma sum_erase_reind {s : ℕ} {E : Type*} [AddCommMonoid E]
    (f : Fin (s + 1) → Finset (Fin (s + 1)) → E) :
    (∑ M : Finset (Fin (s + 1)), ∑ i ∈ M, f i (M.erase i)) =
      ∑ K : Finset (Fin (s + 1)), ∑ i ∈ Finset.univ \ K, f i K := by
  have hl : (∑ M : Finset (Fin (s + 1)), ∑ i ∈ M, f i (M.erase i)) =
      ∑ i : Fin (s + 1), ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin (s + 1)) ↦ i ∈ M),
        f i (M.erase i) :=
    Finset.sum_comm' fun _ _ ↦ by simp
  have hr : (∑ K : Finset (Fin (s + 1)), ∑ i ∈ Finset.univ \ K, f i K) =
      ∑ i : Fin (s + 1), ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin (s + 1)) ↦ i ∉ K),
        f i K :=
    Finset.sum_comm' fun _ _ ↦ by simp
  rw [hl, hr]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_nbij' (fun M ↦ M.erase i) (fun K ↦ insert i K)
    (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩)
    (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
    (fun M hM ↦ Finset.insert_erase (Finset.mem_filter.1 hM).2)
    (fun K hK ↦ Finset.erase_insert (Finset.mem_filter.1 hK).2) fun _ _ ↦ rfl

private lemma obsSubsetGenerator_univ_split (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) {s : ℕ}
    (K : Finset (Fin (s + 1))) (v : BoundedBorelMap (Config Ω (s + 1)) ℝ)
    (h1 : ∀ i ∉ K, obsEnv1Op sys i v = 0)
    (h2 : ∀ i₁ ∉ K, ∀ i₂, obsEnv2Op sys i₁ i₂ v = 0) :
    obsSubsetGenerator sys ε true Finset.univ v =
      obsSubsetGenerator sys ε true K v +
      ε • ∑ i ∈ Finset.univ \ K, obsIntOp sys i v +
      ∑ i₁ ∈ K, ∑ i₂ ∈ Finset.univ \ K, obsEnv2Op sys i₁ i₂ v := by
  ext x
  rw [obsSubsetGenerator_def, obsSubsetGenerator_def]
  simp only [↓reduceIte, add_apply, smul_apply, clm_sum_apply, BoundedBorelMap.add_apply,
    BoundedBorelMap.smul_apply, eval_sum_bbm, smul_eq_mul]
  have hsplit_u (g : Fin (s + 1) → ℝ) :
      (∑ i : Fin (s + 1), g i) = (∑ i ∈ K, g i) + ∑ i ∈ Finset.univ \ K, g i :=
    (Finset.sum_sdiff (Finset.subset_univ K)).symm.trans (add_comm _ _)
  have hEnv1_zero : (∑ i ∈ Finset.univ \ K, obsEnv1Op sys i v x) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [h1 i (Finset.mem_sdiff.1 hi).2, BoundedBorelMap.zero_apply]
  have hEnv2_zero :
      (∑ i₁ ∈ Finset.univ \ K, ∑ i₂ ∈ Finset.univ.erase i₁, obsEnv2Op sys i₁ i₂ v x) = 0 :=
    Finset.sum_eq_zero fun i₁ hi₁ ↦ Finset.sum_eq_zero fun i₂ _ ↦ by
      rw [h2 i₁ (Finset.mem_sdiff.1 hi₁).2 i₂, BoundedBorelMap.zero_apply]
  have hEnv2_in : (∑ i₁ ∈ K, ∑ i₂ ∈ Finset.univ.erase i₁, obsEnv2Op sys i₁ i₂ v x) =
      (∑ i₁ ∈ K, ∑ i₂ ∈ K.erase i₁, obsEnv2Op sys i₁ i₂ v x) +
        ∑ i₁ ∈ K, ∑ i₂ ∈ Finset.univ \ K, obsEnv2Op sys i₁ i₂ v x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
    refine (Finset.sum_sdiff (Finset.erase_subset_erase i₁ (Finset.subset_univ K))).symm.trans
      ((add_comm _ _).trans (congrArg₂ (· + ·) rfl (Finset.sum_congr (by
        ext i₂
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun ⟨h1', h2'⟩ hiK ↦ h2' ⟨h1', hiK⟩,
          fun h ↦ ⟨by rintro rfl; exact h hi₁, fun ⟨_, hiK⟩ ↦ h hiK⟩⟩) fun _ _ ↦ rfl)))
  rw [hsplit_u (fun i ↦ obsIntOp sys i v x), hsplit_u (fun i ↦ obsEnv1Op sys i v x), hEnv1_zero,
    add_zero, hsplit_u (fun i₁ ↦ ∑ i₂ ∈ Finset.univ.erase i₁, obsEnv2Op sys i₁ i₂ v x),
    hEnv2_zero, add_zero, hEnv2_in]
  ring

private lemma unreducedObsTerm_succ_twoBody (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (B : ∀ n, ObservableSector Ω n) (s : ℕ) :
    (unreducedObsTerm (dualBBGKYGenerator sys ε B) (s + 1)).1 =
      (twoBodyObsGenerator sys ε (s + 1) (unreducedObsTerm B (s + 1))).1 := by
  have hsplit : ∀ M : Finset (Fin (s + 1)),
      liftEnvSubsetCLM M (dualBBGKYGenerator sys ε B #M).1 =
        liftEnvSubsetCLM M (twoBodyObsGenerator sys ε #M (B #M)).1 +
        ε • ∑ i ∈ M, obsIntOp sys i (liftEnvSubsetCLM (M.erase i) (B #(M.erase i)).1) +
        ∑ i₁ ∈ M, ∑ i₂ ∈ M.erase i₁, obsEnv2Op sys i₁ i₂
          (liftEnvSubsetCLM (M.erase i₂) (B #(M.erase i₂)).1) := by
    intro M; rcases Nat.eq_zero_or_pos #M with hM0 | hMpos
    · have hMe : M = ∅ := Finset.card_eq_zero.1 hM0; subst hMe
      simp only [Finset.card_empty, dualBBGKYGenerator_zero, Finset.sum_empty, smul_zero,
        add_zero]; rfl
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hMpos.ne'
      exact liftEnvSubsetCLM_dualBBGKY_succ_split sys ε B M hk
  have hEnv2_reind : ∀ (f : Fin (s + 1) → Fin (s + 1) → Finset (Fin (s + 1)) →
        BoundedBorelMap (Config Ω (s + 1)) ℝ),
      (∑ M : Finset (Fin (s + 1)), ∑ i₁ ∈ M, ∑ i₂ ∈ M.erase i₁, f i₁ i₂ (M.erase i₂)) =
        ∑ K : Finset (Fin (s + 1)), ∑ i₁ ∈ K, ∑ i₂ ∈ Finset.univ \ K, f i₁ i₂ K := by
    intro f
    have hM_swap : ∀ M : Finset (Fin (s + 1)),
        (∑ i₁ ∈ M, ∑ i₂ ∈ M.erase i₁, f i₁ i₂ (M.erase i₂)) =
          ∑ i₂ ∈ M, ∑ i₁ ∈ M.erase i₂, f i₁ i₂ (M.erase i₂) := fun M ↦
      Finset.sum_comm' fun i₁ i₂ ↦ by simp only [Finset.mem_erase, ne_comm]; tauto
    simp_rw [hM_swap]
    have hK_swap : ∀ K : Finset (Fin (s + 1)),
        (∑ i₁ ∈ K, ∑ i₂ ∈ Finset.univ \ K, f i₁ i₂ K) =
          ∑ i₂ ∈ Finset.univ \ K, ∑ i₁ ∈ K, f i₁ i₂ K := fun _ ↦ Finset.sum_comm
    simp_rw [hK_swap]
    exact sum_erase_reind fun i₂ K ↦ ∑ i₁ ∈ K, f i₁ i₂ K
  have hrhs : ∀ K : Finset (Fin (s + 1)),
      obsSubsetGenerator sys ε true Finset.univ (liftEnvSubsetCLM K (B #K).1) =
        obsSubsetGenerator sys ε true K (liftEnvSubsetCLM K (B #K).1) +
        ε • ∑ i ∈ Finset.univ \ K, obsIntOp sys i (liftEnvSubsetCLM K (B #K).1) +
        ∑ i₁ ∈ K, ∑ i₂ ∈ Finset.univ \ K, obsEnv2Op sys i₁ i₂ (liftEnvSubsetCLM K (B #K).1) :=
    fun K ↦ obsSubsetGenerator_univ_split sys ε K _
      (fun _ hi ↦ obsEnv1Op_liftEnvSubsetCLM_eq_zero sys hi _)
      (fun _ hi₁ _ ↦ obsEnv2Op_liftEnvSubsetCLM_fst_notMem sys hi₁ _)
  rw [coe_unreducedObsTerm (dualBBGKYGenerator sys ε B), coe_twoBodyObsGenerator_apply,
    coe_unreducedObsTerm B, map_sum]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.smul_sum, liftEnvSubsetCLM_twoBodyObsGenerator]
  rw [sum_erase_reind fun i K ↦ obsIntOp sys i (liftEnvSubsetCLM K (B #K).1),
    hEnv2_reind fun i₁ i₂ K ↦ obsEnv2Op sys i₁ i₂ (liftEnvSubsetCLM K (B #K).1)]
  simp_rw [hrhs, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Intertwining identity between the unreduced two-body generator and `dualBBGKYGenerator`
(`\label{dh}`, `main.tex:402-410`): `unreducedObsTerm (dualBBGKYGenerator sys ε B) s =
twoBodyObsGenerator sys ε s (unreducedObsTerm B s)`. -/
@[simp] theorem unreducedObsTerm_dualBBGKYGenerator (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (B : ∀ n, ObservableSector Ω n) (s : ℕ) :
    unreducedObsTerm (dualBBGKYGenerator sys ε B) s =
      twoBodyObsGenerator sys ε s (unreducedObsTerm B s) := by
  cases s with
  | zero =>
    have hu0 : ∀ F : ∀ n, ObservableSector Ω n, unreducedObsTerm F 0 = F 0 := fun F ↦ by
      apply Subtype.ext; ext x; rw [unreducedObsTerm_apply]
      rw [show (Finset.univ : Finset (Finset (Fin 0))) = {∅} by
        ext K; simp [Finset.eq_empty_of_forall_notMem fun i : Fin 0 ↦ Fin.elim0 i],
        Finset.sum_singleton]
      exact eval_zero_sector F rfl (restrictEnv ∅ x) x (by simp [restrictEnv_apply])
    rw [hu0 (dualBBGKYGenerator sys ε B), hu0 B, dualBBGKYGenerator_zero]
  | succ s => exact Subtype.ext (unreducedObsTerm_succ_twoBody sys ε B s)

/-- Dual intertwining identity: `reducedObsTerm (fun m ↦ twoBodyObsGenerator sys ε m (O m)) s =
dualBBGKYGenerator sys ε (reducedObsTerm O) s`. -/
@[simp] theorem reducedObsTerm_twoBodyObsGenerator (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (O : ∀ n, ObservableSector Ω n) (s : ℕ) :
    reducedObsTerm (fun m ↦ twoBodyObsGenerator sys ε m (O m)) s =
      dualBBGKYGenerator sys ε (reducedObsTerm O) s := by
  have heq : (fun m ↦ twoBodyObsGenerator sys ε m (O m)) =
      fun m ↦ unreducedObsTerm (dualBBGKYGenerator sys ε (reducedObsTerm O)) m := funext fun m ↦ by
    rw [unreducedObsTerm_dualBBGKYGenerator, unreducedObsTerm_reducedObsTerm]
  rw [heq, reducedObsTerm_unreducedObsTerm]

private lemma hasDerivAt_subtype_iff {s : ℕ} {S : Submodule ℝ (BoundedBorelMap (Config Ω s) ℝ)}
    {f : ℝ → ↥S} {f' : ↥S} {t : ℝ} :
    HasDerivAt f f' t ↔ HasDerivAt (fun τ ↦ (f τ : BoundedBorelMap (Config Ω s) ℝ)) f'.1 t := by
  have hnorm : ∀ τ, ‖f τ - f t - (τ - t) • f'‖ = ‖(f τ).1 - (f t).1 - (τ - t) • f'.1‖ :=
    fun _ ↦ rfl
  simp only [hasDerivAt_iff_tendsto]; simp_rw [hnorm]

private lemma hasDerivWithinAt_subtype_iff {s : ℕ}
    {S : Submodule ℝ (BoundedBorelMap (Config Ω s) ℝ)}
    {f : ℝ → ↥S} {f' : ↥S} {U : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' U t ↔
      HasDerivWithinAt (fun τ ↦ (f τ : BoundedBorelMap (Config Ω s) ℝ)) f'.1 U t := by
  have hnorm : ∀ τ, ‖f τ - f t - (τ - t) • f'‖ = ‖(f τ).1 - (f t).1 - (τ - t) • f'.1‖ :=
    fun _ ↦ rfl
  simp only [hasDerivWithinAt_iff_tendsto]; simp_rw [hnorm]

private lemma coe_reducedObsTerm (O : ∀ n, ObservableSector Ω n) (s : ℕ) :
    (reducedObsTerm O s).1 =
      ∑ K : Finset (Fin s), ((-1 : ℝ) ^ (s - #K)) • liftEnvSubsetCLM K (O #K).1 := by
  ext x; rw [reducedObsTerm_apply, eval_sum_bbm]; simp [liftEnvSubsetCLM_apply]

/-- Differentiability of `t ↦ evolveReducedSector sys ε t B₀ s` solving the dual BBGKY
hierarchy. -/
theorem hasDerivAt_evolveReducedSector (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ evolveReducedSector sys ε τ B₀ s)
      (dualBBGKYGenerator sys ε (evolveReducedSector sys ε t B₀) s) t := by
  rw [hasDerivAt_subtype_iff]
  have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ K : Finset (Fin s), ((-1 : ℝ) ^ (s - #K)) •
        liftEnvSubsetCLM K (evolveObservableSector sys.toManyBody ε #K τ
          (unreducedObsTerm B₀ #K)).1)
      (∑ K : Finset (Fin s), ((-1 : ℝ) ^ (s - #K)) •
        liftEnvSubsetCLM K (twoBodyObsGenerator sys ε #K
          (evolveObservableSector sys.toManyBody ε #K t (unreducedObsTerm B₀ #K))).1) t := by
    refine HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset (Fin s)))) fun K _ ↦ ?_
    have hK := (hasDerivAt_subtype_iff.1
      (hasDerivAt_evolveObservableSector sys.toManyBody ε #K (unreducedObsTerm B₀ #K) t))
    rw [← twoBodyObsGenerator_eq_manyBody] at hK
    exact ((liftEnvSubsetCLM (Ω := Ω) K).hasFDerivAt.comp_hasDerivAt t hK).const_smul
      ((-1 : ℝ) ^ (s - #K))
  have heq_f : (fun τ : ℝ ↦ ∑ K : Finset (Fin s), ((-1 : ℝ) ^ (s - #K)) •
        liftEnvSubsetCLM K (evolveObservableSector sys.toManyBody ε #K τ
          (unreducedObsTerm B₀ #K)).1) =
      fun τ ↦ (evolveReducedSector sys ε τ B₀ s).1 := funext fun τ ↦ by
    rw [evolveReducedSector_eq_reducedObsTerm, coe_reducedObsTerm]
  have heq_d : (∑ K : Finset (Fin s), ((-1 : ℝ) ^ (s - #K)) •
        liftEnvSubsetCLM K (twoBodyObsGenerator sys ε #K
          (evolveObservableSector sys.toManyBody ε #K t (unreducedObsTerm B₀ #K))).1) =
      (dualBBGKYGenerator sys ε (evolveReducedSector sys ε t B₀) s).1 := by
    rw [← coe_reducedObsTerm (fun m ↦ twoBodyObsGenerator sys ε m
        (evolveObservableSector sys.toManyBody ε m t (unreducedObsTerm B₀ m))) s,
      reducedObsTerm_twoBodyObsGenerator]
    congr 2; ext1 m; exact (evolveReducedSector_eq_reducedObsTerm sys ε t B₀ m).symm
  rwa [heq_f, heq_d] at hsum

/-- Uniqueness of `ContinuousOn` + `HasDerivWithinAt` solutions of the dual BBGKY hierarchy
Cauchy problem on `[0, ∞)`. -/
theorem eq_evolveReducedSector_of_hasDerivWithinAt (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    {B : ℝ → ∀ n, ObservableSector Ω n}
    (hcont : ∀ s, ContinuousOn (fun τ ↦ B τ s) (Set.Ici 0))
    (hderiv : ∀ s, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ B τ s) (dualBBGKYGenerator sys ε (B t) s) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ) :
    B t s = evolveReducedSector sys ε t (B 0) s := by
  let O : ℝ → ∀ m, ObservableSector Ω m := fun τ m ↦ unreducedObsTerm (B τ) m
  have hOeq : ∀ m, O t m = evolveObservableSector sys.toManyBody ε m t (O 0 m) := fun m ↦ by
    have hO_coe : (fun τ ↦ (O τ m).1) = fun τ ↦ ∑ K : Finset (Fin m),
        liftEnvSubsetCLM K (B τ #K).1 := funext fun τ ↦ coe_unreducedObsTerm (B τ) m
    have hOcont : ContinuousOn (fun τ ↦ O τ m) (Set.Ici 0) := by
      rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff, Function.comp_def]
      change ContinuousOn (fun τ ↦ (O τ m).1) (Set.Ici 0)
      rw [hO_coe]; refine continuousOn_finsetSum Finset.univ fun K _ ↦ ?_
      exact (liftEnvSubsetCLM K).continuous.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn (hcont #K))
    have hOderiv : ∀ τ ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ O r m) (manyBodyObsGenerator sys.toManyBody ε m (O τ m))
          (Set.Ici τ) τ := fun τ hτ ↦ by
      rw [hasDerivWithinAt_subtype_iff, hO_coe]
      have hsum : HasDerivWithinAt (fun r ↦ ∑ K : Finset (Fin m), liftEnvSubsetCLM K (B r #K).1)
          (∑ K : Finset (Fin m), liftEnvSubsetCLM K (dualBBGKYGenerator sys ε (B τ) #K).1)
          (Set.Ici τ) τ :=
        HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Finset (Fin m)))) fun K _ ↦
          (liftEnvSubsetCLM (Ω := Ω) K).hasFDerivAt.comp_hasDerivWithinAt τ
            (hasDerivWithinAt_subtype_iff.1 (hderiv #K τ hτ))
      have hd_eq : (∑ K : Finset (Fin m),
            liftEnvSubsetCLM K (dualBBGKYGenerator sys ε (B τ) #K).1) =
          (manyBodyObsGenerator sys.toManyBody ε m (O τ m)).1 := by
        rw [← coe_unreducedObsTerm, unreducedObsTerm_dualBBGKYGenerator,
          twoBodyObsGenerator_eq_manyBody]
      rwa [hd_eq] at hsum
    exact eq_evolveObservableSector_of_hasDerivWithinAt sys.toManyBody ε m hOcont hOderiv ht
  rw [← reducedObsTerm_unreducedObsTerm (B t) s, show unreducedObsTerm (B t) = O t from rfl,
    funext hOeq, evolveReducedSector_eq_reducedObsTerm]

/-- Global uniqueness of differentiable solutions of the dual BBGKY hierarchy Cauchy problem for
all `t : ℝ`. -/
theorem eq_evolveReducedSector_of_hasDerivAt (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    {B : ℝ → ∀ n, ObservableSector Ω n}
    (hderiv : ∀ s t, HasDerivAt (fun τ ↦ B τ s) (dualBBGKYGenerator sys ε (B t) s) t)
    (t : ℝ) (s : ℕ) :
    B t s = evolveReducedSector sys ε t (B 0) s := by
  let O : ℝ → ∀ m, ObservableSector Ω m := fun τ m ↦ unreducedObsTerm (B τ) m
  have hOeq : ∀ m, O t m = evolveObservableSector sys.toManyBody ε m t (O 0 m) := fun m ↦ by
    let L := manyBodyObsGenerator sys.toManyBody ε m
    have hO_coe : (fun τ ↦ (O τ m).1) = fun τ ↦ ∑ K : Finset (Fin m),
        liftEnvSubsetCLM K (B τ #K).1 := funext fun τ ↦ coe_unreducedObsTerm (B τ) m
    have hOderiv : ∀ τ : ℝ, HasDerivAt (fun r ↦ O r m) (L (O τ m)) τ := fun τ ↦ by
      rw [hasDerivAt_subtype_iff, hO_coe]
      have hsum : HasDerivAt (fun r ↦ ∑ K : Finset (Fin m), liftEnvSubsetCLM K (B r #K).1)
          (∑ K : Finset (Fin m), liftEnvSubsetCLM K (dualBBGKYGenerator sys ε (B τ) #K).1) τ :=
        HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset (Fin m)))) fun K _ ↦
          (liftEnvSubsetCLM (Ω := Ω) K).hasFDerivAt.comp_hasDerivAt τ
            (hasDerivAt_subtype_iff.1 (hderiv #K τ))
      have hd_eq : (∑ K : Finset (Fin m),
            liftEnvSubsetCLM K (dualBBGKYGenerator sys ε (B τ) #K).1) = (L (O τ m)).1 := by
        rw [← coe_unreducedObsTerm, unreducedObsTerm_dualBBGKYGenerator,
          twoBodyObsGenerator_eq_manyBody]
      rwa [hd_eq] at hsum
    have hOcont : Continuous (fun r ↦ O r m) :=
      continuous_iff_continuousAt.2 fun τ ↦ (hOderiv τ).continuousAt
    rw [evolveObservableSector_def]
    rcases le_total 0 t with ht | ht
    · exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hOcont.continuousOn
        (fun τ _ ↦ (hOderiv τ).hasDerivWithinAt) ht
    · have hrev : ∀ τ : ℝ, HasDerivAt (fun r ↦ O (-r) m) ((-L) (O (-τ) m)) τ := fun τ ↦ by
        have hc := (hOderiv (-τ)).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_neg τ)
        simpa [Function.comp_def, neg_one_smul, neg_apply] using hc
      have hsol := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt (A := -L)
        (hOcont.comp continuous_neg).continuousOn (fun τ _ ↦ (hrev τ).hasDerivWithinAt)
        (neg_nonneg.2 ht)
      simpa [neg_neg, smul_neg, neg_smul] using hsol
  rw [← reducedObsTerm_unreducedObsTerm (B t) s, show unreducedObsTerm (B t) = O t from rfl,
    funext hOeq, evolveReducedSector_eq_reducedObsTerm]

/-- **Theorem 1** (`main.tex:501-507`): For initial data `B₀ : ObservableSeq Ω γ hγ` (`0 < γ`,
`0 ≤ ε`), the reduced observable sequence `B(t) := evolveReducedSector sys ε t B₀.term` satisfies:
1. Initial condition `B 0 s = B₀.term s`,
2. Membership in `C_γ` for all `t ≥ 0` (`evolveReducedSeq` with bound `exp (2 * γ) * B₀.norm`),
3. Classical differentiability solving the dual BBGKY hierarchy for all `t : ℝ`,
4. Global uniqueness among classical solutions on `ℝ` and uniqueness among `ContinuousOn` +
   `HasDerivWithinAt` solutions on `[0, ∞)` with the same initial data. -/
theorem theorem1_dualBBGKY_cauchy_solution {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (B₀ : ObservableSeq Ω γ hγ) :
    (∀ s, evolveReducedSector sys ε 0 B₀.term s = B₀.term s) ∧
    (∀ t : ℝ≥0, (evolveReducedSeq sys hε t B₀).term =
      evolveReducedSector sys ε (t : ℝ) B₀.term ∧
      (evolveReducedSeq sys hε t B₀).norm ≤ Real.exp (2 * γ) * B₀.norm) ∧
    (∀ s t, HasDerivAt (fun τ : ℝ ↦ evolveReducedSector sys ε τ B₀.term s)
      (dualBBGKYGenerator sys ε (evolveReducedSector sys ε t B₀.term) s) t) ∧
    (∀ (B : ℝ → ∀ n, ObservableSector Ω n),
      (∀ s, B 0 s = B₀.term s) →
      (∀ s t, HasDerivAt (fun τ ↦ B τ s) (dualBBGKYGenerator sys ε (B t) s) t) →
      ∀ t s, B t s = evolveReducedSector sys ε t B₀.term s) ∧
    (∀ (B : ℝ → ∀ n, ObservableSector Ω n),
      (∀ s, B 0 s = B₀.term s) →
      (∀ s, ContinuousOn (fun τ ↦ B τ s) (Set.Ici 0)) →
      (∀ s, ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ B τ s) (dualBBGKYGenerator sys ε (B t) s) (Set.Ici t) t) →
      ∀ {t : ℝ}, 0 ≤ t → ∀ s, B t s = evolveReducedSector sys ε t B₀.term s) :=
  ⟨evolveReducedSector_zero_time sys ε B₀.term,
   fun t ↦ ⟨funext (evolveReducedSeq_term sys hε t B₀), norm_evolveReducedSeq_le sys hε t B₀⟩,
   fun s t ↦ hasDerivAt_evolveReducedSector sys ε B₀.term s t,
   fun B h0 hderiv t s ↦ by
     rw [eq_evolveReducedSector_of_hasDerivAt sys ε hderiv t s, funext h0],
   fun B h0 hcont hderiv _ ht s ↦ by
     rw [eq_evolveReducedSector_of_hasDerivWithinAt sys ε hcont hderiv ht s, funext h0]⟩

private def singleSectorObsSeq {γ : ℝ} {hγ : 0 < γ} (r : ℕ) (b : ObservableSector Ω r) :
    ObservableSeq Ω γ hγ where
  term m := if h : m = r then h.symm ▸ b else 0
  bddAbove := by
    refine ⟨max ((γ ^ r / (r ! : ℝ)) * ‖b‖) 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : m = r
    · subst hm; simp
    · simp [hm]

private lemma singleSectorObsSeq_term_coe {γ : ℝ} {hγ : 0 < γ} (r : ℕ)
    (b : ObservableSector Ω r) (m : ℕ) :
    ((singleSectorObsSeq (γ := γ) (hγ := hγ) r b).term m).1 =
      if h : m = r then h.symm ▸ b.1 else 0 := by
  change (if h : m = r then h.symm ▸ b else 0).1 = _
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma apply_bbm_card_eq {m k : ℕ} (F : ∀ n, BoundedBorelMap (Config Ω n) ℝ)
    (h : m = k) : (h ▸ F m) = F k := by
  subst h; rfl

private lemma apply_bbm_eval_eq {m k : ℕ} (F : ∀ n, BoundedBorelMap (Config Ω n) ℝ)
    (h : m = k) (y : Config Ω m) : F m y = F k (h ▸ y) := by
  subst h; rfl

omit [MeasurableSpace Ω] in
private lemma restrictEnv_univ_cast {s : ℕ} (hcard : #(Finset.univ : Finset (Fin s)) = s)
    (x : Config Ω s) : (hcard ▸ restrictEnv (Finset.univ : Finset (Fin s)) x) = x := by
  have hfn : ⇑((Finset.univ : Finset (Fin s)).orderEmbOfFin hcard) = id :=
    (Finset.orderEmbOfFin_unique hcard (fun _ ↦ Finset.mem_univ _) strictMono_id).symm
  rw [eq_rec_restrictEnv, hfn]; rfl

private lemma liftEnvSubsetCLM_comp_liftEnvSubsetCLM {s : ℕ} (M : Finset (Fin s))
    (L : Finset (Fin #M)) (g : BoundedBorelMap (Config Ω #L) ℝ) :
    liftEnvSubsetCLM M (liftEnvSubsetCLM L g) =
      liftEnvSubsetCLM (L.map (M.orderEmbOfFin rfl).toEmbedding)
        ((Finset.card_map (M.orderEmbOfFin rfl).toEmbedding).symm ▸ g) := by
  let emb := (M.orderEmbOfFin rfl).toEmbedding
  let K := L.map emb
  have hcard : #K = #L := Finset.card_map emb
  have hfn : (fun i : Fin #L ↦ M.orderEmbOfFin rfl (L.orderEmbOfFin rfl i)) =
      K.orderEmbOfFin hcard := by
    refine Finset.orderEmbOfFin_unique hcard (fun i ↦ Finset.mem_map.2
      ⟨L.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem L rfl i, rfl⟩) ?_
    exact (M.orderEmbOfFin rfl).strictMono.comp (L.orderEmbOfFin rfl).strictMono
  ext x
  rw [liftEnvSubsetCLM_apply, liftEnvSubsetCLM_apply, restrictEnv_apply, restrictEnv_apply,
    liftEnvSubsetCLM_cast_apply K hcard g x, eq_rec_restrictEnv K hcard x]
  dsimp only; congr 2; exact funext fun i ↦ congrArg x.2 (congrFun hfn i)

private lemma sum_liftEnvSubsetCLM_nested (F : ∀ m, BoundedBorelMap (Config Ω m) ℝ) {s : ℕ}
    (M : Finset (Fin s)) :
    liftEnvSubsetCLM M (∑ L : Finset (Fin #M), liftEnvSubsetCLM L (F #L)) =
      ∑ K ∈ M.powerset, liftEnvSubsetCLM K (F #K) := by
  rw [map_sum]
  let emb := (M.orderEmbOfFin rfl).toEmbedding
  refine Finset.sum_nbij' (fun L ↦ L.map emb) (fun K ↦ K.preimage emb emb.injective.injOn)
    (fun L _ ↦ Finset.mem_powerset.2 fun a ha ↦ by
      rcases Finset.mem_map.1 ha with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem M rfl i)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp)
    (fun K hK ↦ by
      ext a; simp only [Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨i, hi, hia⟩ ↦ hia ▸ hi, fun ha ↦ ?_⟩
      have haM : a ∈ Finset.univ.map emb := by
        simpa [emb, Finset.map_orderEmbOfFin_univ] using Finset.mem_powerset.1 hK ha
      rcases Finset.mem_map.1 haM with ⟨i, _, rfl⟩; exact ⟨i, ha, rfl⟩)
    fun L _ ↦ ?_
  rw [liftEnvSubsetCLM_comp_liftEnvSubsetCLM, apply_bbm_card_eq F (Finset.card_map emb).symm]

private lemma sum_alternating_powerset_bbm {s : ℕ}
    (f : Finset (Fin s) → BoundedBorelMap (Config Ω s) ℝ) :
    (∑ M : Finset (Fin s), ((-1 : ℝ) ^ (s - #M)) • ∑ K ∈ M.powerset, f K) =
      f Finset.univ := by
  classical
  have hite : ∀ M : Finset (Fin s),
      ((-1 : ℝ) ^ (s - #M)) • (∑ K ∈ M.powerset, f K) =
        ∑ K : Finset (Fin s), if K ⊆ M then ((-1 : ℝ) ^ (s - #M)) • f K else 0 := fun M ↦ by
    rw [Finset.smul_sum, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext K; simp) fun _ _ ↦ rfl
  simp_rw [hite]; rw [Finset.sum_comm]
  have hinner : ∀ K : Finset (Fin s),
      (∑ M : Finset (Fin s), if K ⊆ M then ((-1 : ℝ) ^ (s - #M)) • f K else 0) =
        if K = Finset.univ then f K else 0 := fun K ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_smul]
    have hbij : (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin s) ↦ K ⊆ M),
        (-1 : ℝ) ^ (s - #M)) = ∑ S ∈ (Finset.univ \ K).powerset, (-1 : ℝ) ^ #S :=
      Finset.sum_nbij' (fun M ↦ Finset.univ \ M) (fun S ↦ Finset.univ \ S)
        (fun _ hM ↦ Finset.mem_powerset.2
          (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.mem_filter.1 hM).2))
        (fun S hS ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a haK ↦ Finset.mem_sdiff.2
          ⟨Finset.mem_univ a, fun haS ↦
            (Finset.mem_sdiff.1 (Finset.mem_powerset.1 hS haS)).2 haK⟩⟩)
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) fun _ _ ↦ by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hpow : (∑ S ∈ (Finset.univ \ K).powerset, (-1 : ℝ) ^ #S) =
        if Finset.univ \ K = ∅ then 1 else 0 := by
      simpa [Int.cast_sum, apply_ite (Int.cast (R := ℝ))] using congrArg (Int.cast (R := ℝ))
        (Finset.sum_powerset_neg_one_pow_card (x := Finset.univ \ K))
    have hiff : Finset.univ \ K = ∅ ↔ K = Finset.univ := Finset.sdiff_eq_empty_iff_subset.trans
      ⟨Finset.Subset.antisymm (Finset.subset_univ K), fun h ↦ h ▸ Finset.Subset.rfl⟩
    rw [hbij, hpow]; split_ifs with h₁ h₂ h₂ <;> simp_all
  simp [hinner]

private lemma raw_eq_evolveReducedSector_of_unreduced (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (F : ∀ m, BoundedBorelMap (Config Ω m) ℝ)
    (hunred : ∀ s : ℕ, (∑ M : Finset (Fin s), liftEnvSubsetCLM M (F #M)) =
      (evolveObservableSector sys.toManyBody ε s t (unreducedObsTerm B₀ s)).1) (s : ℕ) :
    F s = (evolveReducedSector sys ε t B₀ s).1 := by
  rw [evolveReducedSector_eq_reducedObsTerm, coe_reducedObsTerm]
  have hterm : ∀ M : Finset (Fin s),
      liftEnvSubsetCLM M (evolveObservableSector sys.toManyBody ε #M t
        (unreducedObsTerm B₀ #M)).1 = ∑ K ∈ M.powerset, liftEnvSubsetCLM K (F #K) := fun M ↦ by
    rw [← hunred #M, sum_liftEnvSubsetCLM_nested]
  simp_rw [hterm]
  rw [sum_alternating_powerset_bbm (fun K ↦ liftEnvSubsetCLM K (F #K))]
  have hcard : #(Finset.univ : Finset (Fin s)) = s := by simp
  ext x
  rw [liftEnvSubsetCLM_apply, apply_bbm_eval_eq F hcard, restrictEnv_univ_cast hcard x]

private lemma solsDualBBGKY_of_eq_evolveReducedSector {γ : ℝ} {hγ : 0 < γ}
    (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (A : ℝ → ∀ {s : ℕ}, Finset (Fin s) →
      BoundedBorelMap (Config Ω s) ℝ →L[ℝ] BoundedBorelMap (Config Ω s) ℝ)
    (heq : ∀ (B₀ : ObservableSeq Ω γ hγ) {t : ℝ}, 0 ≤ t → ∀ s : ℕ,
      (∑ K : Finset (Fin s), A t K (liftEnvSubsetCLM K (B₀.term #K).1)) =
        (evolveReducedSector sys ε t B₀.term s).1) :
    ∃ hmem : ∀ (B₀ : ObservableSeq Ω γ hγ) (t : ℝ) (s : ℕ), 0 ≤ t →
        (∑ K : Finset (Fin s), A t K (liftEnvSubsetCLM K (B₀.term #K).1)) ∈
          observableSectorSubmodule Ω s,
      ∀ (B₀ : ObservableSeq Ω γ hγ),
        let BA : ℝ → ∀ s, ObservableSector Ω s := fun t s ↦
          if ht : 0 ≤ t then ⟨_, hmem B₀ t s ht⟩ else B₀.term s
        (∀ s, BA 0 s = B₀.term s) ∧
        (∀ s, ContinuousOn (fun τ ↦ BA τ s) (Set.Ici 0)) ∧
        (∀ s, ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun τ ↦ BA τ s) (dualBBGKYGenerator sys ε (BA t) s) (Set.Ici t) t) := by
  have hmem : ∀ (B₀ : ObservableSeq Ω γ hγ) (t : ℝ) (s : ℕ), 0 ≤ t →
      (∑ K : Finset (Fin s), A t K (liftEnvSubsetCLM K (B₀.term #K).1)) ∈
        observableSectorSubmodule Ω s :=
    fun B₀ t s ht ↦ heq B₀ ht s ▸ (evolveReducedSector sys ε t B₀.term s).2
  refine ⟨hmem, fun B₀ ↦ ?_⟩
  have hBA_eq : ∀ {τ : ℝ} (hτ : 0 ≤ τ) (s : ℕ),
      (if ht : 0 ≤ τ then (⟨_, hmem B₀ τ s ht⟩ : ObservableSector Ω s) else B₀.term s) =
        evolveReducedSector sys ε τ B₀.term s := fun hτ s ↦ by
    simp only [hτ, ↓reduceDIte]; exact Subtype.ext (heq B₀ hτ s)
  refine ⟨fun s ↦ by dsimp only; rw [hBA_eq le_rfl s, evolveReducedSector_zero_time], fun s ↦ ?_,
    fun s t (ht : 0 ≤ t) ↦ ?_⟩
  · have hcont_ev : Continuous fun τ : ℝ ↦ evolveReducedSector sys ε τ B₀.term s :=
      continuous_iff_continuousAt.2 fun τ ↦
        (hasDerivAt_evolveReducedSector sys ε B₀.term s τ).continuousAt
    exact hcont_ev.continuousOn.congr fun τ (hτ : 0 ≤ τ) ↦ hBA_eq hτ s
  · have hd := (hasDerivAt_evolveReducedSector sys ε B₀.term s t).hasDerivWithinAt (s := Set.Ici t)
    rw [show dualBBGKYGenerator sys ε (evolveReducedSector sys ε t B₀.term) s =
        dualBBGKYGenerator sys ε (fun n ↦
          if ht' : 0 ≤ t then ⟨_, hmem B₀ t n ht'⟩ else B₀.term n) s from by
        congr 1; ext1 n; exact (hBA_eq ht n).symm] at hd
    exact hd.congr (fun τ (hτ : t ≤ τ) ↦ hBA_eq (ht.trans hτ) s) (hBA_eq ht s)

/-- **Criterion (`\label{mo}` / Liouville semigroup form)** (`main.tex:479-493`): given
generating operators `A t K` for the expansion `(\ref{sdh})`, the candidate sequence `B_A(t)`
solves the dual BBGKY Cauchy problem (`\ref{dh}`–`\ref{dhi}`) on `[0, ∞)` for every
`B₀ : ObservableSeq Ω γ hγ` if and only if its unreduced transform satisfies
`unreducedObsTerm (B_A t) s = evolveObservableSector sys.toManyBody ε s t (unreducedObsTerm B₀ s)`
for all `B₀`, `t ≥ 0`, and `s`. Necessity follows from Cauchy-problem uniqueness
(`eq_evolveReducedSector_of_hasDerivWithinAt`); sufficiency follows by Möbius inversion of
`\label{mo}` together with `hasDerivAt_evolveReducedSector`. -/
theorem criterion_dualBBGKY_unreduced_iff {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    (ε : ℝ) (A : ℝ → ∀ {s : ℕ}, Finset (Fin s) →
      BoundedBorelMap (Config Ω s) ℝ →L[ℝ] BoundedBorelMap (Config Ω s) ℝ) :
    (∃ hmem : ∀ (B₀ : ObservableSeq Ω γ hγ) (t : ℝ) (s : ℕ), 0 ≤ t →
        (∑ K : Finset (Fin s), A t K (liftEnvSubsetCLM K (B₀.term #K).1)) ∈
          observableSectorSubmodule Ω s,
      ∀ (B₀ : ObservableSeq Ω γ hγ),
        let BA : ℝ → ∀ s, ObservableSector Ω s := fun t s ↦
          if ht : 0 ≤ t then ⟨_, hmem B₀ t s ht⟩ else B₀.term s
        (∀ s, BA 0 s = B₀.term s) ∧
        (∀ s, ContinuousOn (fun τ ↦ BA τ s) (Set.Ici 0)) ∧
        (∀ s, ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun τ ↦ BA τ s) (dualBBGKYGenerator sys ε (BA t) s) (Set.Ici t) t)) ↔
      (∀ (B₀ : ObservableSeq Ω γ hγ) {t : ℝ}, 0 ≤ t → ∀ s : ℕ,
        (∑ M : Finset (Fin s), liftEnvSubsetCLM M
          (∑ K : Finset (Fin #M), A t K (liftEnvSubsetCLM K (B₀.term #K).1))) =
          (evolveObservableSector sys.toManyBody ε s t (unreducedObsTerm B₀.term s)).1) := by
  refine ⟨fun ⟨hmem, hsol⟩ B₀ t ht s ↦ ?_, fun hunred ↦ ?_⟩
  · obtain ⟨h0, hcont, hderiv⟩ := hsol B₀
    have huniq : ∀ m, (if ht' : 0 ≤ t then
        (⟨_, hmem B₀ t m ht'⟩ : ObservableSector Ω m) else B₀.term m) =
        evolveReducedSector sys ε t B₀.term m := fun m ↦ by
      have h := eq_evolveReducedSector_of_hasDerivWithinAt sys ε hcont hderiv ht m
      simpa only [funext h0] using h
    have hBA_coe : ∀ m, (∑ K : Finset (Fin m), A t K (liftEnvSubsetCLM K (B₀.term #K).1)) =
        (evolveReducedSector sys ε t B₀.term m).1 := fun m ↦ by
      have hm := congrArg Subtype.val (huniq m)
      simpa only [ht, ↓reduceDIte] using hm
    simp_rw [hBA_coe]
    have hu := congrArg Subtype.val (unreducedObsTerm_evolveReducedSector sys ε t B₀.term s)
    rwa [coe_unreducedObsTerm] at hu
  · refine solsDualBBGKY_of_eq_evolveReducedSector sys ε A fun B₀ t ht s ↦ ?_
    exact raw_eq_evolveReducedSector_of_unreduced sys ε t B₀.term
      (fun m ↦ ∑ K : Finset (Fin m), A t K (liftEnvSubsetCLM K (B₀.term #K).1))
      (fun m ↦ hunred B₀ ht m) s

private lemma clm_sum_apply_dh {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → E →L[ℝ] F) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma noncommProd_congr_dh {M α : Type*} [Monoid M] {s t : Finset α}
    (hst : s = t) {f g : α → M} (hfg : ∀ x ∈ s, f x = g x)
    (hs : (s : Set α).Pairwise fun a b ↦ Commute (f a) (f b))
    (ht : (t : Set α).Pairwise fun a b ↦ Commute (g a) (g b)) :
    s.noncommProd f hs = t.noncommProd g ht := by
  subst hst; exact Finset.noncommProd_congr rfl hfg hs

private lemma sum_finpartition_blockOp_apply {s : ℕ} (K : Finset (Fin s))
    (A : Finset (ClusterElem (Finset.univ \ K)) →
      BoundedBorelMap (Config Ω s) ℝ →L[ℝ] BoundedBorelMap (Config Ω s) ℝ)
    (hcomm : ∀ B₁ B₂, Disjoint B₁ B₂ → Commute (A B₁) (A B₂))
    (v : BoundedBorelMap (Config Ω s) ℝ)
    (henv : ∀ B : Finset (ClusterElem (Finset.univ \ K)), none ∉ B → B.Nonempty →
      A B v = if #B = 1 then v else 0) :
    (∑ P : Finpartition (Finset.univ : Finset (ClusterElem (Finset.univ \ K))),
        P.parts.noncommProd A (pairwise_commute_parts P hcomm)) v =
      ∑ C : Finset ↥(Finset.univ \ K), A (insert none (C.image some)) v := by
  classical
  let Z : Finset (Fin s) := Finset.univ \ K
  let U : Finset ↥Z → Finset (ClusterElem Z) := fun C ↦ insert none (C.image some)
  have hU_ne : ∀ C : Finset ↥Z, (U C).Nonempty := fun _ ↦ ⟨none, Finset.mem_insert_self _ _⟩
  have hnone_mem : (none : ClusterElem Z) ∈ (Finset.univ : Finset (ClusterElem Z)) :=
    Finset.mem_univ _
  rw [clm_sum_apply_dh]
  let singPred : Finpartition (Finset.univ : Finset (ClusterElem Z)) → Prop :=
    fun P ↦ ∀ B ∈ P.parts.erase (P.part none), #B = 1
  have hUC_part : ∀ P : Finpartition (Finset.univ : Finset (ClusterElem Z)),
      U (Finset.univ.filter fun z : ↥Z ↦ (some z : ClusterElem Z) ∈ P.part none) =
        P.part none := fun P ↦ by
    ext o; cases o with
    | none => exact iff_of_true (Finset.mem_insert_self _ _) (P.mem_part hnone_mem)
    | some z =>
      simp [U, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  have hsplit : ∀ P : Finpartition (Finset.univ : Finset (ClusterElem Z)),
      (P.parts.noncommProd A (pairwise_commute_parts P hcomm)) v = A (P.part none)
        (((P.parts.erase (P.part none)).noncommProd A ((pairwise_commute_parts P hcomm).mono
          (Finset.coe_subset.2 (Finset.erase_subset _ _)))) v) := fun P ↦ by
    have hins : P.parts = insert (P.part none) (P.parts.erase (P.part none)) :=
      (Finset.insert_erase (P.part_mem.2 hnone_mem)).symm
    rw [noncommProd_congr_dh hins (fun _ _ ↦ rfl) _
        (by rw [← hins]; exact pairwise_commute_parts P hcomm),
      Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase _ _),
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hkill : ∀ P : Finpartition (Finset.univ : Finset (ClusterElem Z)), ¬ singPred P →
      (P.parts.noncommProd A (pairwise_commute_parts P hcomm)) v = 0 := fun P hnot ↦ by
    dsimp only [singPred] at hnot; push Not at hnot; obtain ⟨B₀, hB₀_er, hB₀_card⟩ := hnot
    have hnB₀ : none ∉ B₀ := fun hn ↦ (Finset.mem_erase.1 hB₀_er).1
      (P.part_eq_of_mem (Finset.mem_of_mem_erase hB₀_er) hn).symm
    have hB₀_zero : A B₀ v = 0 := by
      simpa [hB₀_card] using henv B₀ hnB₀ (P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hB₀_er))
    rw [hsplit P, ← Finset.noncommProd_erase_mul (P.parts.erase (P.part none)) hB₀_er A _,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hB₀_zero, map_zero, map_zero]
  have hkeep : ∀ P : Finpartition (Finset.univ : Finset (ClusterElem Z)), singPred P →
      (P.parts.noncommProd A (pairwise_commute_parts P hcomm)) v = A (P.part none) v :=
    fun P hP ↦ by
    rw [hsplit P]; refine congrArg (A (P.part none)) (Finset.noncommProd_induction _ A _
      (fun T ↦ T v = v) (fun _ _ h₁ h₂ ↦ by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h₂, h₁]) rfl fun B hB ↦ ?_)
    have hn : none ∉ B := fun hnB ↦
      (Finset.mem_erase.1 hB).1 (P.part_eq_of_mem (Finset.mem_of_mem_erase hB) hnB).symm
    simpa [hP B hB] using henv B hn (P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hB))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ singPred,
    Finset.sum_eq_zero fun P hP ↦ hkill P (Finset.mem_filter.1 hP).2, add_zero]
  let mkPart (C : Finset ↥Z) : Finpartition (Finset.univ : Finset (ClusterElem Z)) :=
    Finpartition.disjUnionCompl (Finset.subset_univ (U C)) ⊤ ⊥
  have hmk_none : ∀ C : Finset ↥Z, (mkPart C).part none = U C := fun C ↦
    (Finpartition.part_disjUnionCompl_of_mem (Finset.subset_univ (U C)) ⊤ ⊥
      (Finset.mem_insert_self _ _)).trans (Finpartition.part_top (Finset.mem_insert_self _ _))
  refine Finset.sum_nbij'
    (fun P ↦ Finset.univ.filter fun z : ↥Z ↦ (some z : ClusterElem Z) ∈ P.part none)
    mkPart (fun _ _ ↦ Finset.mem_univ _)
    (fun C _ ↦ by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun B hB ↦ ?_⟩
      have hparts_mk : (mkPart C).parts =
          {U C} ∪ (⊥ : Finpartition ((Finset.univ : Finset (ClusterElem Z)) \ U C)).parts := by
        rw [Finpartition.parts_disjUnionCompl, Finpartition.parts_top (hU_ne C).ne_empty]
      have hBer := Finset.mem_erase.1 hB; rw [hmk_none C] at hBer
      rcases Finset.mem_union.1 (hparts_mk ▸ hBer.2) with hBU | hBbot
      · exact (hBer.1 (Finset.mem_singleton.1 hBU)).elim
      · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.1 hBbot; exact Finset.card_singleton x)
    (fun P hP ↦ by
      have hPsing : singPred P := (Finset.mem_filter.1 hP).2
      let C := Finset.univ.filter fun z : ↥Z ↦ (some z : ClusterElem Z) ∈ P.part none
      refine Finpartition.ext_of_part fun x hx ↦ ?_
      by_cases hxN : x ∈ U C
      · rw [Finpartition.part_disjUnionCompl_of_mem (Finset.subset_univ (U C)) ⊤ ⊥ hxN,
          Finpartition.part_top hxN, hUC_part P]
        exact ((P.mem_part_iff_part_eq_part hx hnone_mem).1 (hUC_part P ▸ hxN)).symm
      · rw [Finpartition.part_disjUnionCompl_of_notMem (Finset.subset_univ (U C)) ⊤ ⊥ hx hxN,
          Finpartition.part_bot (Finset.mem_sdiff.2 ⟨hx, hxN⟩)]
        obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (hPsing (P.part x) (Finset.mem_erase.2
          ⟨fun heq ↦ hxN ((hUC_part P).symm ▸ heq ▸ P.mem_part hx), P.part_mem.2 hx⟩))
        exact (hy.trans (congrArg singleton
          (Finset.mem_singleton.1 (hy ▸ P.mem_part hx)).symm)).symm)
    (fun C _ ↦ by
      rw [hmk_none C]; ext z
      simp [U, Finset.mem_filter, Finset.mem_insert, Finset.mem_image])
    (fun P hP ↦ by
      rw [hkeep P (Finset.mem_filter.1 hP).2]
      exact congrArg (fun S ↦ A S v) (hUC_part P).symm)

/-- **Criterion (cluster-expansion form)** (`main.tex:469-493`): for any family of block
generating operators `A t K B` whose disjoint blocks commute, whose pure-environment blocks act as
the identity on singletons and annihilate multi-entity blocks on lifted observables, and whose
tracer-containing blocks are lift-compatible across sectors, the expansion
`B_A(t)_s = ∑ K, A t K Finset.univ (liftEnvSubsetCLM K (B₀.term #K).1)` solves the
dual BBGKY Cauchy problem (`\ref{dh}`–`\ref{dhi}`) on `[0, ∞)` for every
`B₀ : ObservableSeq Ω γ hγ` if and only if the operators `A` themselves satisfy the cluster
expansion of the Liouville semigroup `exp (t • Λ)` on `unreducedObsTerm B₀`. -/
theorem criterion_dualBBGKY_clusterExpansion_iff {γ : ℝ} {hγ : 0 < γ}
    (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (A : ℝ → ∀ {s : ℕ} (K : Finset (Fin s)), Finset (ClusterElem (Finset.univ \ K)) →
      BoundedBorelMap (Config Ω s) ℝ →L[ℝ] BoundedBorelMap (Config Ω s) ℝ)
    (hcomm : ∀ (t : ℝ) {s : ℕ} (K : Finset (Fin s))
      (B₁ B₂ : Finset (ClusterElem (Finset.univ \ K))),
      Disjoint B₁ B₂ → Commute (A t K B₁) (A t K B₂))
    (henv : ∀ (t : ℝ) {s : ℕ} (K : Finset (Fin s)) (b : BoundedBorelMap (Config Ω #K) ℝ)
      (B : Finset (ClusterElem (Finset.univ \ K))), none ∉ B → B.Nonempty →
      A t K B (liftEnvSubsetCLM K b) = if #B = 1 then liftEnvSubsetCLM K b else 0)
    (hlift : ∀ (t : ℝ) {s : ℕ} (M : Finset (Fin s)) (L : Finset (Fin #M))
      (b : BoundedBorelMap (Config Ω #L) ℝ),
      let emb := (M.orderEmbOfFin rfl).toEmbedding
      let K := L.map emb
      liftEnvSubsetCLM M (A t L Finset.univ (liftEnvSubsetCLM L b)) =
        A t K (insert none ((Finset.univ.filter fun z : ↥(Finset.univ \ K) ↦ z.1 ∈ M).image some))
          (liftEnvSubsetCLM K ((Finset.card_map emb).symm ▸ b))) :
    (∃ hmem : ∀ (B₀ : ObservableSeq Ω γ hγ) (t : ℝ) (s : ℕ), 0 ≤ t →
        (∑ K : Finset (Fin s), A t K Finset.univ (liftEnvSubsetCLM K (B₀.term #K).1)) ∈
          observableSectorSubmodule Ω s,
      ∀ (B₀ : ObservableSeq Ω γ hγ),
        let BA : ℝ → ∀ s, ObservableSector Ω s := fun t s ↦
          if ht : 0 ≤ t then ⟨_, hmem B₀ t s ht⟩ else B₀.term s
        (∀ s, BA 0 s = B₀.term s) ∧
        (∀ s, ContinuousOn (fun τ ↦ BA τ s) (Set.Ici 0)) ∧
        (∀ s, ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun τ ↦ BA τ s) (dualBBGKYGenerator sys ε (BA t) s) (Set.Ici t) t)) ↔
      (∀ (B₀ : ObservableSeq Ω γ hγ) {t : ℝ}, 0 ≤ t → ∀ s : ℕ,
        (∑ K : Finset (Fin s),
          (∑ P : Finpartition (Finset.univ : Finset (ClusterElem (Finset.univ \ K))),
            P.parts.noncommProd (A t K) (pairwise_commute_parts P (hcomm t K)))
          (liftEnvSubsetCLM K (B₀.term #K).1)) =
          (evolveObservableSector sys.toManyBody ε s t (unreducedObsTerm B₀.term s)).1) := by
  rw [criterion_dualBBGKY_unreduced_iff sys ε (fun t {_} K ↦ A t K Finset.univ)]
  refine forall_congr' fun B₀ ↦ forall_congr' fun t ↦ forall_congr' fun _ ↦
    forall_congr' fun s ↦ ?_
  have hlhs_eq : (∑ M : Finset (Fin s), liftEnvSubsetCLM M
        (∑ L : Finset (Fin #M), A t L Finset.univ (liftEnvSubsetCLM L (B₀.term #L).1))) =
      ∑ K : Finset (Fin s),
        (∑ P : Finpartition (Finset.univ : Finset (ClusterElem (Finset.univ \ K))),
          P.parts.noncommProd (A t K) (pairwise_commute_parts P (hcomm t K)))
        (liftEnvSubsetCLM K (B₀.term #K).1) := by
    have hstep1 : ∀ K : Finset (Fin s),
        (∑ P : Finpartition (Finset.univ : Finset (ClusterElem (Finset.univ \ K))),
          P.parts.noncommProd (A t K) (pairwise_commute_parts P (hcomm t K)))
          (liftEnvSubsetCLM K (B₀.term #K).1) =
        ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin s) ↦ K ⊆ M),
          A t K (insert none ((Finset.univ.filter fun z : ↥(Finset.univ \ K) ↦ z.1 ∈ M).image some))
            (liftEnvSubsetCLM K (B₀.term #K).1) := fun K ↦ by
      rw [sum_finpartition_blockOp_apply K (A t K) (hcomm t K) _ (henv t K (B₀.term #K).1)]
      refine Finset.sum_nbij' (fun C ↦ K ∪ C.image Subtype.val)
        (fun M ↦ Finset.univ.filter fun z : ↥(Finset.univ \ K) ↦ z.1 ∈ M)
        (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun C _ ↦ by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Subtype.exists]
          refine ⟨?_, fun hzC ↦ Or.inr ⟨z.1, z.2, hzC, rfl⟩⟩
          rintro (hzK | ⟨a, haZ, haC, hav⟩)
          · exact ((Finset.mem_sdiff.1 z.2).2 hzK).elim
          · exact (Subtype.ext hav : (⟨a, haZ⟩ : ↥(Finset.univ \ K)) = z) ▸ haC)
        (fun M hM ↦ by
          have hKM : K ⊆ M := (Finset.mem_filter.1 hM).2; ext i
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Subtype.exists]
          refine ⟨fun h ↦ h.elim (fun hiK ↦ hKM hiK) fun ⟨_, _, hiM, heq⟩ ↦ heq ▸ hiM,
            fun hiM ↦ ?_⟩
          by_cases hiK : i ∈ K
          · exact Or.inl hiK
          · exact Or.inr ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiK⟩, hiM, rfl⟩)
        fun C _ ↦ by
          refine congrArg (fun S : Finset ↥(Finset.univ \ K) ↦
            A t K (insert none (S.image some)) _) ?_
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Subtype.exists]
          refine ⟨fun hzC ↦ Or.inr ⟨z.1, z.2, hzC, rfl⟩, ?_⟩
          rintro (hzK | ⟨a, haZ, haC, hav⟩)
          · exact ((Finset.mem_sdiff.1 z.2).2 hzK).elim
          · exact (Subtype.ext hav : (⟨a, haZ⟩ : ↥(Finset.univ \ K)) = z) ▸ haC
    have hstep2 : ∀ M : Finset (Fin s),
        liftEnvSubsetCLM M
          (∑ L : Finset (Fin #M), A t L Finset.univ (liftEnvSubsetCLM L (B₀.term #L).1)) =
        ∑ K ∈ M.powerset,
          A t K (insert none ((Finset.univ.filter fun z : ↥(Finset.univ \ K) ↦ z.1 ∈ M).image some))
            (liftEnvSubsetCLM K (B₀.term #K).1) := fun M ↦ by
      rw [map_sum]
      let emb := (M.orderEmbOfFin rfl).toEmbedding
      refine Finset.sum_nbij' (fun L ↦ L.map emb) (fun K ↦ K.preimage emb emb.injective.injOn)
        (fun L _ ↦ Finset.mem_powerset.2 fun a ha ↦ by
          rcases Finset.mem_map.1 ha with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem M rfl i)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp)
        (fun K hK ↦ by
          ext a; simp only [Finset.mem_map, Finset.mem_preimage]
          refine ⟨fun ⟨i, hi, hia⟩ ↦ hia ▸ hi, fun ha ↦ ?_⟩
          have haM : a ∈ Finset.univ.map emb := by
            simpa [emb, Finset.map_orderEmbOfFin_univ] using Finset.mem_powerset.1 hK ha
          rcases Finset.mem_map.1 haM with ⟨i, _, rfl⟩; exact ⟨i, ha, rfl⟩)
        fun L _ ↦ ?_
      rw [hlift t M L (B₀.term #L).1, apply_bbm_card_eq (fun n ↦ (B₀.term n).1)
        (Finset.card_map emb).symm]
    simp_rw [hstep1, hstep2]
    trans ∑ M : Finset (Fin s), ∑ K : Finset (Fin s), if K ⊆ M then
        A t K (insert none ((Finset.univ.filter fun z : ↥(Finset.univ \ K) ↦ z.1 ∈ M).image some))
          (liftEnvSubsetCLM K (B₀.term #K).1) else 0
    · refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext K; simp) fun _ _ ↦ rfl
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun K _ ↦ (Finset.sum_filter _ _).symm
  rw [hlhs_eq]

private lemma eq_rec_sector_coe (B₀ : ∀ n, ObservableSector Ω n) {m r : ℕ} (h : m = r) :
    (B₀ m).1 = h.symm ▸ (B₀ r).1 := by
  subst h; rfl

/-- **Criterion (Cauchy-problem generating-operator form)** (`main.tex:479-493`): given
generating operators `A t K` for the expansion `(\ref{sdh})`, the induced sequence `B_A(t)` solves
the dual BBGKY Cauchy problem (`\ref{dh}`–`\ref{dhi}`) on `[0, ∞)` for every
`B₀ : ObservableSeq Ω γ hγ` if and only if for all `t ≥ 0`, `s`, `r`, and
`b : ObservableSector Ω r`, the symmetrized lifted action of `A t K` over
`{K : Finset (Fin s) // #K = r}` agrees with that of the semigroup cumulants `obsCumulant`; the
full block-operator cluster expansion characterization is proved in
`criterion_dualBBGKY_clusterExpansion_iff` and `criterion_cluster_expansion_iff`. -/
theorem criterion_dualBBGKY_solution_iff {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    (ε : ℝ) (A : ℝ → ∀ {s : ℕ}, Finset (Fin s) →
      BoundedBorelMap (Config Ω s) ℝ →L[ℝ] BoundedBorelMap (Config Ω s) ℝ) :
    (∃ hmem : ∀ (B₀ : ObservableSeq Ω γ hγ) (t : ℝ) (s : ℕ), 0 ≤ t →
        (∑ K : Finset (Fin s), A t K (liftEnvSubsetCLM K (B₀.term #K).1)) ∈
          observableSectorSubmodule Ω s,
      ∀ (B₀ : ObservableSeq Ω γ hγ),
        let BA : ℝ → ∀ s, ObservableSector Ω s := fun t s ↦
          if ht : 0 ≤ t then ⟨_, hmem B₀ t s ht⟩ else B₀.term s
        (∀ s, BA 0 s = B₀.term s) ∧
        (∀ s, ContinuousOn (fun τ ↦ BA τ s) (Set.Ici 0)) ∧
        (∀ s, ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun τ ↦ BA τ s) (dualBBGKYGenerator sys ε (BA t) s) (Set.Ici t) t)) ↔
      (∀ {t : ℝ}, 0 ≤ t → ∀ (s r : ℕ) (b : ObservableSector Ω r),
        (∑ K : {K : Finset (Fin s) // #K = r},
          A t K.1 (liftEnvSubsetCLM K.1 (K.2.symm ▸ b.1))) =
          ∑ K : {K : Finset (Fin s) // #K = r},
            obsCumulant sys ε t K.1 (Finset.univ \ K.1) disjoint_sdiff_self_right
              (liftEnvSubsetCLM K.1 (K.2.symm ▸ b.1))) := by
  refine ⟨fun hsol t ht s r b ↦ ?_, fun hsym ↦ ?_⟩
  · let B₀ : ObservableSeq Ω γ hγ := singleSectorObsSeq r b
    have hunred := (criterion_dualBBGKY_unreduced_iff sys ε A).1 hsol B₀ ht
    have hraw := raw_eq_evolveReducedSector_of_unreduced sys ε t B₀.term
      (fun m ↦ ∑ K : Finset (Fin m), A t K (liftEnvSubsetCLM K (B₀.term #K).1))
      (fun m ↦ hunred m) s
    rw [coe_evolveReducedSector] at hraw
    have hzero : ∀ {T : Finset (Fin s) →
          BoundedBorelMap (Config Ω s) ℝ →L[ℝ] BoundedBorelMap (Config Ω s) ℝ},
        (∑ K : Finset (Fin s), T K (liftEnvSubsetCLM K (B₀.term #K).1)) =
          ∑ K : {K : Finset (Fin s) // #K = r},
            T K.1 (liftEnvSubsetCLM K.1 (K.2.symm ▸ b.1)) := fun {T} ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin s))))
          (p := fun K ↦ #K = r)]
      have hdrop : (∑ K ∈ Finset.univ.filter (fun K : Finset (Fin s) ↦ ¬ #K = r),
          T K (liftEnvSubsetCLM K (B₀.term #K).1)) = 0 := Finset.sum_eq_zero fun K hK ↦ by
        have hne : #K ≠ r := (Finset.mem_filter.1 hK).2
        rw [singleSectorObsSeq_term_coe]; split_ifs with h
        · exact absurd h hne
        · simp
      rw [hdrop, add_zero,
        ← Finset.sum_attach (Finset.univ.filter (fun K : Finset (Fin s) ↦ #K = r))]
      refine Finset.sum_nbij' (fun K ↦ ⟨K.1, (Finset.mem_filter.1 K.2).2⟩)
        (fun K ↦ ⟨K.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, K.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_attach _ _)
        (fun K _ ↦ Subtype.ext rfl) (fun K _ ↦ Subtype.ext rfl) fun K _ ↦ ?_
      have hcard : #K.1 = r := (Finset.mem_filter.1 K.2).2
      rw [singleSectorObsSeq_term_coe]; split_ifs; rfl
    rwa [hzero, hzero] at hraw
  · refine solsDualBBGKY_of_eq_evolveReducedSector sys ε A fun B₀ t ht s ↦ ?_
    have hfib : ∀ (T : Finset (Fin s) →
          BoundedBorelMap (Config Ω s) ℝ →L[ℝ] BoundedBorelMap (Config Ω s) ℝ),
        (∑ K : Finset (Fin s), T K (liftEnvSubsetCLM K (B₀.term #K).1)) =
          ∑ r ∈ Finset.range (s + 1), ∑ K : {K : Finset (Fin s) // #K = r},
            T K.1 (liftEnvSubsetCLM K.1 (K.2.symm ▸ (B₀.term r).1)) := fun T ↦ by
      have hp := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin s))))
        (t := Finset.range (s + 1)) (g := Finset.card)
        (fun K _ ↦ Finset.mem_range.2
          (Nat.lt_succ_iff.2 (K.card_le_univ.trans_eq (Fintype.card_fin s))))
        (fun K ↦ T K (liftEnvSubsetCLM K (B₀.term #K).1))).symm
      rw [hp]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_attach (Finset.univ.filter (fun K : Finset (Fin s) ↦ #K = r))]
      refine Finset.sum_nbij' (fun K ↦ ⟨K.1, (Finset.mem_filter.1 K.2).2⟩)
        (fun K ↦ ⟨K.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, K.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_attach _ _)
        (fun K _ ↦ Subtype.ext rfl) (fun K _ ↦ Subtype.ext rfl) fun K _ ↦ ?_
      have hcard : #K.1 = r := (Finset.mem_filter.1 K.2).2
      rw [eq_rec_sector_coe B₀.term hcard]
    rw [hfib (fun K ↦ A t K), coe_evolveReducedSector,
      hfib (fun K ↦ obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right)]
    exact Finset.sum_congr rfl fun r _ ↦ hsym ht s r (B₀.term r)

/-- Specialization of the necessity direction of `criterion_dualBBGKY_solution_iff` to `r = 0`:
any generating family `A` producing dual BBGKY Cauchy solutions agrees on `K = ∅` with
`obsCumulant sys ε t ∅ Finset.univ` on all lifted tracer observables. -/
theorem criterion_dualBBGKY_empty_eq_obsCumulant {γ : ℝ} {hγ : 0 < γ}
    (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (A : ℝ → ∀ {s : ℕ}, Finset (Fin s) →
      BoundedBorelMap (Config Ω s) ℝ →L[ℝ] BoundedBorelMap (Config Ω s) ℝ)
    (hsol : ∃ hmem : ∀ (B₀ : ObservableSeq Ω γ hγ) (t : ℝ) (s : ℕ), 0 ≤ t →
        (∑ K : Finset (Fin s), A t K (liftEnvSubsetCLM K (B₀.term #K).1)) ∈
          observableSectorSubmodule Ω s,
      ∀ (B₀ : ObservableSeq Ω γ hγ),
        let BA : ℝ → ∀ s, ObservableSector Ω s := fun t s ↦
          if ht : 0 ≤ t then ⟨_, hmem B₀ t s ht⟩ else B₀.term s
        (∀ s, BA 0 s = B₀.term s) ∧
        (∀ s, ContinuousOn (fun τ ↦ BA τ s) (Set.Ici 0)) ∧
        (∀ s, ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun τ ↦ BA τ s) (dualBBGKYGenerator sys ε (BA t) s) (Set.Ici t) t))
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ) (b₀ : ObservableSector Ω 0) :
    A t (∅ : Finset (Fin s)) (liftEnvSubsetCLM ∅ b₀.1) =
      obsCumulant sys ε t ∅ Finset.univ (Finset.disjoint_empty_left _)
        (liftEnvSubsetCLM ∅ b₀.1) := by
  have h0 := (criterion_dualBBGKY_solution_iff sys ε A).1 hsol ht s 0 b₀
  have hunique : (Finset.univ : Finset {K : Finset (Fin s) // #K = 0}) =
      {⟨∅, Finset.card_empty⟩} := by
    ext K; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, true_iff]
    exact Finset.card_eq_zero.1 K.2
  rw [hunique, Finset.sum_singleton, Finset.sum_singleton] at h0
  refine h0.trans ?_
  exact (by rintro _ _ rfl; rfl :
    ∀ (Z : Finset (Fin s)) (hZ : Disjoint ∅ Z), Z = Finset.univ →
      obsCumulant sys ε t ∅ Z hZ (liftEnvSubsetCLM ∅ b₀.1) =
        obsCumulant sys ε t ∅ Finset.univ (Finset.disjoint_empty_left _)
          (liftEnvSubsetCLM ∅ b₀.1)) (Finset.univ \ ∅) disjoint_sdiff_self_right Finset.sdiff_empty

/-! ### Additive-Type and Tracer-Only Reduced Observables -/

private def coord0Obs (O₀₁ : BoundedBorelMap Ω ℝ) : ObservableSector Ω 1 :=
  ⟨BoundedBorelMap.compL (fun x : Config Ω 1 ↦ x.2 0)
      (by fun_prop : Measurable fun x : Config Ω 1 ↦ x.2 0) O₀₁, by
    rw [mem_observableSectorSubmodule, isEnvSymmetric_iff]; intro σ x
    simp [permuteEnv_apply, Subsingleton.elim (σ 0) 0]⟩

private def additiveTerm (O₁₀ : ObservableSector Ω 0) (O₀₁ : BoundedBorelMap Ω ℝ) :
    ∀ n : ℕ, ObservableSector Ω n
  | 0 => O₁₀
  | 1 => coord0Obs O₀₁
  | _ + 2 => 0

/-- Additive-type reduced observable `(O_{1+0}(u), O_{0+1}(u_1), 0, ...)` in `C_γ` (repaired from
the printed `B^{(1)}(0) = (0, O_{1+0}(u), O_{0+1}(u_1), 0, ...)` at `main.tex:509-511`; see
`README.md#formalization-notes`). -/
def additiveReducedObservable {γ : ℝ} {hγ : 0 < γ} (O₁₀ : ObservableSector Ω 0)
    (O₀₁ : BoundedBorelMap Ω ℝ) : ObservableSeq Ω γ hγ where
  term := additiveTerm O₁₀ O₀₁
  bddAbove := by
    refine ⟨max ‖O₁₀‖ (γ * ‖coord0Obs O₀₁‖), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n with _ | _ | n
    · simp [additiveTerm]
    · simp [additiveTerm]
    · simp [additiveTerm, le_max_of_le_left (norm_nonneg _)]

@[simp] theorem additiveReducedObservable_zero {γ : ℝ} {hγ : 0 < γ}
    (O₁₀ : ObservableSector Ω 0) (O₀₁ : BoundedBorelMap Ω ℝ) :
    (additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁).term 0 = O₁₀ := by
  unfold additiveReducedObservable additiveTerm; rfl

@[simp] theorem additiveReducedObservable_one_apply {γ : ℝ} {hγ : 0 < γ}
    (O₁₀ : ObservableSector Ω 0) (O₀₁ : BoundedBorelMap Ω ℝ) (x : Config Ω 1) :
    ((additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁).term 1).1 x = O₀₁ (x.2 0) := by
  unfold additiveReducedObservable additiveTerm coord0Obs; simp

@[simp] theorem additiveReducedObservable_add_two {γ : ℝ} {hγ : 0 < γ}
    (O₁₀ : ObservableSector Ω 0) (O₀₁ : BoundedBorelMap Ω ℝ) (n : ℕ) :
    (additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁).term (n + 2) = 0 := by
  unfold additiveReducedObservable additiveTerm; rfl

private lemma additiveReducedObservable_coe_ge_two {γ : ℝ} {hγ : 0 < γ}
    (O₁₀ : ObservableSector Ω 0) (O₀₁ : BoundedBorelMap Ω ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ((additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁).term m).1 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp

private lemma sum_finset_card_le_one {s : ℕ} {E : Type*} [AddCommMonoid E]
    (f : Finset (Fin s) → E) (hf : ∀ K : Finset (Fin s), 2 ≤ #K → f K = 0) :
    (∑ K : Finset (Fin s), f K) = f ∅ + ∑ j : Fin s, f {j} := by
  let P0 : Finset (Fin s) → Prop := fun K ↦ #K = 0
  let P1 : Finset (Fin s) → Prop := fun K ↦ #K = 1
  have hdisj : Disjoint (Finset.univ.filter P0) (Finset.univ.filter P1) :=
    Finset.disjoint_filter.2 fun _ _ h0 h1 ↦ by omega
  have hrest : ∀ K ∈ (Finset.univ \ (Finset.univ.filter P0 ∪ Finset.univ.filter P1)), f K = 0 := by
    intro K hK; refine hf K ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      P0, P1, not_or] at hK
    omega
  have hP1 : Finset.univ.filter P1 =
      (Finset.univ : Finset (Fin s)).image (fun j ↦ ({j} : Finset (Fin s))) := by
    ext K; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P1,
      Finset.card_eq_one]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.filter P0 ∪ Finset.univ.filter P1)),
    Finset.sum_eq_zero hrest, zero_add, Finset.sum_union hdisj,
    show Finset.univ.filter P0 = {∅} by ext K; simp [P0, Finset.card_eq_zero],
    Finset.sum_singleton, hP1,
    Finset.sum_image fun j₁ _ j₂ _ h ↦ Finset.singleton_injective h]

/-- Unreduced observable corresponding to an additive-type reduced observable:
`O_{1+s}(u, u_1, ..., u_s) = O_{1+0}(u) + ∑ j, O_{0+1}(u_j)`. -/
theorem unreducedObsTerm_additiveReducedObservable {γ : ℝ} {hγ : 0 < γ}
    (O₁₀ : ObservableSector Ω 0) (O₀₁ : BoundedBorelMap Ω ℝ) (s : ℕ) (x : Config Ω s) :
    (unreducedObsTerm (additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁).term s).1 x =
      O₁₀.1 (x.1, Fin.elim0) + ∑ j : Fin s, O₀₁ (x.2 j) := by
  rw [unreducedObsTerm_apply, sum_finset_card_le_one (fun K ↦
      ((additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁).term #K).1 (restrictEnv K x))
      fun K hK ↦ by
    rw [additiveReducedObservable_coe_ge_two O₁₀ O₀₁ hK, BoundedBorelMap.zero_apply]]
  congr 1
  · exact eval_zero_sector _ Finset.card_empty (restrictEnv ∅ x) (x.1, Fin.elim0)
      (by simp [restrictEnv_apply])
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcard : #({j} : Finset (Fin s)) = 1 := Finset.card_singleton j
    rw [apply_sector_eq hcard, additiveReducedObservable_one_apply,
      eq_rec_restrictEnv ({j} : Finset (Fin s)) hcard x]
    exact congrArg (fun k ↦ O₀₁ (x.2 k))
      (Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem ({j} : Finset (Fin s)) hcard 0))

/-- Simplified cumulant expansion for evolved additive-type observables (`\label{af}`,
`main.tex:514-518`). -/
theorem evolveReducedSector_additiveReducedObservable {γ : ℝ} {hγ : 0 < γ}
    (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) (O₁₀ : ObservableSector Ω 0)
    (O₀₁ : BoundedBorelMap Ω ℝ) (s : ℕ) :
    (evolveReducedSector sys ε t
        (additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁).term s).1 =
      obsCumulant sys ε t (∅ : Finset (Fin s)) Finset.univ (Finset.disjoint_empty_left _)
        (liftEnvSubsetCLM ∅ O₁₀.1) +
      ∑ j : Fin s, obsCumulant sys ε t ({j} : Finset (Fin s)) (Finset.univ \ {j})
        disjoint_sdiff_self_right
        (liftEnvSubsetCLM {j}
          ((additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁).term 1).1) := by
  rw [coe_evolveReducedSector, sum_finset_card_le_one (fun K ↦ obsCumulant sys ε t K
      (Finset.univ \ K) disjoint_sdiff_self_right
      (liftEnvSubsetCLM K
        ((additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁).term #K).1)) fun K hK ↦ by
    rw [additiveReducedObservable_coe_ge_two O₁₀ O₀₁ hK, ContinuousLinearMap.map_zero,
      ContinuousLinearMap.map_zero]]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ rfl)
  exact (by rintro _ _ rfl; rfl : ∀ (Z : Finset (Fin s)) (hZ : Disjoint ∅ Z), Z = Finset.univ →
      obsCumulant sys ε t ∅ Z hZ (liftEnvSubsetCLM ∅ O₁₀.1) =
        obsCumulant sys ε t ∅ Finset.univ (Finset.disjoint_empty_left _)
          (liftEnvSubsetCLM ∅ O₁₀.1)) (Finset.univ \ ∅) disjoint_sdiff_self_right Finset.sdiff_empty

/-- Single-sector tracer-only reduced observable `B^{(0)} = (O_{1+0}(u), 0, 0, ...)` in `C_γ`. -/
def tracerOnlyReducedObservable {γ : ℝ} {hγ : 0 < γ} (O₁₀ : ObservableSector Ω 0) :
    ObservableSeq Ω γ hγ :=
  additiveReducedObservable O₁₀ 0

@[simp] theorem tracerOnlyReducedObservable_zero {γ : ℝ} {hγ : 0 < γ}
    (O₁₀ : ObservableSector Ω 0) :
    (tracerOnlyReducedObservable (γ := γ) (hγ := hγ) O₁₀).term 0 = O₁₀ :=
  additiveReducedObservable_zero O₁₀ 0

@[simp] theorem tracerOnlyReducedObservable_succ {γ : ℝ} {hγ : 0 < γ}
    (O₁₀ : ObservableSector Ω 0) (n : ℕ) :
    (tracerOnlyReducedObservable (γ := γ) (hγ := hγ) O₁₀).term (n + 1) = 0 := by
  cases n with
  | zero =>
    apply Subtype.ext; ext x
    change ((additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ 0).term 1).1 x =
      (0 : BoundedBorelMap _ ℝ) x
    rw [additiveReducedObservable_one_apply]; rfl
  | succ n => exact additiveReducedObservable_add_two O₁₀ 0 n

theorem dualBBGKYGenerator_tracerOnly_zero {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    (ε : ℝ) (O₁₀ : ObservableSector Ω 0) :
    dualBBGKYGenerator sys ε (tracerOnlyReducedObservable (γ := γ) (hγ := hγ) O₁₀).term 0 =
      twoBodyObsGenerator sys ε 0 O₁₀ := by
  simp only [dualBBGKYGenerator_zero, tracerOnlyReducedObservable_zero]

theorem coe_dualBBGKYGenerator_tracerOnly_one {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    (ε : ℝ) (O₁₀ : ObservableSector Ω 0) :
    (dualBBGKYGenerator sys ε (tracerOnlyReducedObservable (γ := γ) (hγ := hγ) O₁₀).term 1).1 =
      ε • obsIntOp sys 0 (omitEnvCLM 0 O₁₀.1) := by
  have hsum2 : (∑ j₁ : Fin 1, ∑ j₂ ∈ Finset.univ.erase j₁,
      obsEnv2Op sys j₁ j₂ (omitEnvCLM j₂ O₁₀.1)) = 0 :=
    Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ hj₂ ↦
      absurd (Subsingleton.elim j₂ j₁) (Finset.mem_erase.1 hj₂).1
  rw [coe_dualBBGKYGenerator_succ_simplified, tracerOnlyReducedObservable_succ O₁₀ 0,
    tracerOnlyReducedObservable_zero O₁₀, ContinuousLinearMap.map_zero, Submodule.coe_zero,
    hsum2, add_zero, Fin.sum_univ_one, zero_add]

@[simp] theorem dualBBGKYGenerator_tracerOnly_add_two {γ : ℝ} {hγ : 0 < γ}
    (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (O₁₀ : ObservableSector Ω 0) (n : ℕ) :
    dualBBGKYGenerator sys ε (tracerOnlyReducedObservable (γ := γ) (hγ := hγ) O₁₀).term (n + 2) =
      0 := by
  apply Subtype.ext
  rw [coe_dualBBGKYGenerator_succ_simplified, tracerOnlyReducedObservable_succ O₁₀ (n + 1),
    tracerOnlyReducedObservable_succ O₁₀ n, ContinuousLinearMap.map_zero, Submodule.coe_zero,
    Submodule.coe_zero]
  simp only [ContinuousLinearMap.map_zero, Finset.sum_const_zero, smul_zero, add_zero]

end DualBBGKYHierarchy

end

end Papers.arxiv_2412_09137

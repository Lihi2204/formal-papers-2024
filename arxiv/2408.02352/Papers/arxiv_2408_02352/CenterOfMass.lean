module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn, "Networks of Pendula with
Diffusive Interactions", arXiv:2408.02352 (v1), https://arxiv.org/abs/2408.02352. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.02352/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2408_02352.AntiSynchrony
public import Papers.arxiv_2408_02352.System

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Anti-Synchrony Flow Invariance and Centre of Mass Dynamics

Specialization of the odd-balanced matched-partition invariance criterion to the coupled-pendula
Hamiltonian system, together with the centre-of-mass equations, the equilibrium property on
anti-synchrony subspaces (with connectedness counterexample), and the strong-coupling harmonic
oscillator approximation from Section 3.1 (`sections/general_theory.tex`) of Bonetto,
Jardón-Kojakhmetov, and Kuehn, *Networks of Pendula with Diffusive Interactions*
(`arXiv:2408.02352v1`).

## Main declarations

- **Coupled-pendula anti-synchrony invariance**:
  - `Papers.arxiv_2408_02352.pendulumAntiSynchronySubspace`,
    `Papers.arxiv_2408_02352.mem_pendulumAntiSynchronySubspace_iff`,
    `Papers.arxiv_2408_02352.IsOddBalanced.mapsTo_vectorField`,
    `Papers.arxiv_2408_02352.IsOddBalanced.isOrbit_mem_pendulumAntiSynchronySubspace`,
    `Papers.arxiv_2408_02352.isOddBalanced_of_mapsTo_all_pendulum_vectorField`.
- **Centre of mass coordinates and equations**:
  - `Papers.arxiv_2408_02352.centerOfMassQ`, `Papers.arxiv_2408_02352.centerOfMassP`,
    `Papers.arxiv_2408_02352.sum_adj_partialY_eq_zero`,
    `Papers.arxiv_2408_02352.sum_adj_partialX_eq_zero`,
    `Papers.arxiv_2408_02352.hasDerivAt_centerOfMass_of_isOrbit`.
- **Centre of mass on anti-synchrony subspaces**:
  - `Papers.arxiv_2408_02352.centerOfMass_eq_zero_of_isOddBalanced_connected`,
    `Papers.arxiv_2408_02352.disconnected_centerOfMass_nonzero_counterexample`.
- **Strong-coupling harmonic approximation**:
  - `Papers.arxiv_2408_02352.rescaledQ`, `Papers.arxiv_2408_02352.rescaledP`,
    `Papers.arxiv_2408_02352.hasDerivAt_rescaled_centerOfMass_of_isOrbit`,
    `Papers.arxiv_2408_02352.abs_sin_sub_self_le`,
    `Papers.arxiv_2408_02352.rescaled_centerOfMass_harmonic_error_le`,
    `Papers.arxiv_2408_02352.rescaled_centerOfMass_harmonic_isBigO`,
    `Papers.arxiv_2408_02352.rescaled_centerOfMass_harmonic_error_le_of_norm_le`.

## Source correspondence

Corresponds to `sections/general_theory.tex`:
- `\label{thm:odd}` (lines 75–77): `pendulumAntiSynchronySubspace`,
  `IsOddBalanced.mapsTo_vectorField`, `IsOddBalanced.isOrbit_mem_pendulumAntiSynchronySubspace`,
  `isOddBalanced_of_mapsTo_all_pendulum_vectorField`.
- `\label{eq:bar_qp}`, `\label{eq:average_system}`, `\label{eq:average_second_order}`
  (lines 97–109, 126–132): `centerOfMassQ`, `centerOfMassP`, `sum_adj_partialY_eq_zero`,
  `sum_adj_partialX_eq_zero`, `hasDerivAt_centerOfMass_of_isOrbit`.
- Proposition 2 (unlabelled in TeX, lines 112–124):
  `centerOfMass_eq_zero_of_isOddBalanced_connected`,
  `disconnected_centerOfMass_nonzero_counterexample`.
- Proposition 3 (`\label{prop:frequency}`, lines 146–191): `rescaledQ`, `rescaledP`,
  `hasDerivAt_rescaled_centerOfMass_of_isOrbit`, `abs_sin_sub_self_le`,
  `rescaled_centerOfMass_harmonic_error_le`, `rescaled_centerOfMass_harmonic_isBigO`,
  `rescaled_centerOfMass_harmonic_error_le_of_norm_le`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02352

open scoped Topology

/-! ### Coupled-pendula specialization of the anti-synchrony theorem -/

section PendulumAntiSynchrony

variable {V : Type*}

/-- Canonical linear equivalence identifying phase space `(V → ℝ) × (V → ℝ)` with `V → ℝ × ℝ`. -/
def phaseSpaceEquiv : ((V → ℝ) × (V → ℝ)) ≃ₗ[ℝ] (V → ℝ × ℝ) where
  toFun z i := (z.1 i, z.2 i)
  invFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  left_inv z := by cases z; rfl
  right_inv x := by funext i; exact Prod.eta (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma phaseSpaceEquiv_apply (z : (V → ℝ) × (V → ℝ)) (i : V) :
    phaseSpaceEquiv z i = (z.1 i, z.2 i) := rfl

@[simp]
lemma phaseSpaceEquiv_symm_apply (x : V → ℝ × ℝ) :
    phaseSpaceEquiv.symm x = (fun i ↦ (x i).1, fun i ↦ (x i).2) := rfl

/-- The anti-synchrony linear subspace of coupled-pendula phase space associated to a matched
partition `P`: pairs `(q, p)` with `(q i, p i) = (-q j, -p j)` whenever `P.cls i = -P.cls j`. -/
def pendulumAntiSynchronySubspace (P : MatchedPartition V) :
    Submodule ℝ ((V → ℝ) × (V → ℝ)) :=
  (antiSynchronySubspace (ℝ × ℝ) P).comap phaseSpaceEquiv.toLinearMap

@[simp]
theorem mem_pendulumAntiSynchronySubspace_iff {P : MatchedPartition V}
    {z : (V → ℝ) × (V → ℝ)} :
    z ∈ pendulumAntiSynchronySubspace P ↔
      ∀ i j, P.cls i = -P.cls j → z.1 i = -z.1 j ∧ z.2 i = -z.2 j := by
  change (∀ i j, P.cls i = -P.cls j → (z.1 i, z.2 i) = -(z.1 j, z.2 j)) ↔ _
  simp [Prod.ext_iff]

section FiniteInvariance

variable [Fintype V]

/-- Sufficiency of odd-balance for the coupled-pendula vector field: if `P` is odd-balanced on `Γ`,
then `vectorField Γ G κ` maps `pendulumAntiSynchronySubspace P` into itself. -/
theorem IsOddBalanced.mapsTo_vectorField {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {P : MatchedPartition V} (hP : IsOddBalanced Γ P) (G : DiffusiveInteraction) (κ : ℝ)
    {z : (V → ℝ) × (V → ℝ)} (hz : z ∈ pendulumAntiSynchronySubspace P) :
    vectorField Γ G κ z ∈ pendulumAntiSynchronySubspace P := by
  let g : ℝ × ℝ → ℝ × ℝ := fun u ↦ (u.2, -Real.sin u.1)
  let h : ℝ × ℝ → ℝ × ℝ := fun u ↦ (κ * G.partialY u.1 u.2, -(κ * G.partialX u.1 u.2))
  have hg : ∀ u, g (-u) = -g u := fun ⟨x, y⟩ ↦ by
    apply Prod.ext <;> simp [g, Real.sin_neg]
  have hh : ∀ u, h (-u) = -h u := fun ⟨x, y⟩ ↦ by
    apply Prod.ext
    · dsimp only [h, Prod.fst_neg, Prod.snd_neg]
      rw [G.partialY_neg, mul_neg]
    · dsimp only [h, Prod.fst_neg, Prod.snd_neg]
      rw [G.partialX_neg, mul_neg]
  have hx : phaseSpaceEquiv z ∈ antiSynchronySubspace (ℝ × ℝ) P := hz
  have hmap := hP.mapsTo_oddDiffVectorField hg hh hx
  have heq : phaseSpaceEquiv (vectorField Γ G κ z) =
      oddDiffVectorField Γ g h (phaseSpaceEquiv z) := by
    funext i
    rw [oddDiffVectorField_apply]
    have hsum_fst :
        (∑ j : V, if Γ.Adj i j then h (phaseSpaceEquiv z i - phaseSpaceEquiv z j) else 0).1 =
          κ * ∑ j : V, if Γ.Adj i j then
            G.partialY (z.1 i - z.1 j) (z.2 i - z.2 j) else 0 := by
      rw [Prod.fst_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [h]
    have hsum_snd :
        (∑ j : V, if Γ.Adj i j then h (phaseSpaceEquiv z i - phaseSpaceEquiv z j) else 0).2 =
          -(κ * ∑ j : V, if Γ.Adj i j then
            G.partialX (z.1 i - z.1 j) (z.2 i - z.2 j) else 0) := by
      rw [Prod.snd_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [h]
    apply Prod.ext
    · rw [Prod.fst_add, hsum_fst]
      simp only [phaseSpaceEquiv_apply, vectorField_fst, vectorFieldQ_def]
      rfl
    · rw [Prod.snd_add, hsum_snd]
      simp only [phaseSpaceEquiv_apply, vectorField_snd, vectorFieldP_def, sub_eq_add_neg]
      rfl
  change phaseSpaceEquiv (vectorField Γ G κ z) ∈ antiSynchronySubspace (ℝ × ℝ) P
  rw [heq]
  exact hmap

/-- Explicit class-averaging linear projection onto `antiSynchronySubspace ℝ P`. -/
private noncomputable def antiSyncProjScalar (P : MatchedPartition V) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x i :=
    ((∑ k ∈ P.part (P.cls i), x k) / (P.part (P.cls i)).card -
     (∑ k ∈ P.part (-P.cls i), x k) / (P.part (-P.cls i)).card) / 2
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

private lemma antiSyncProjScalar_mem (P : MatchedPartition V) (x : V → ℝ) :
    antiSyncProjScalar P x ∈ antiSynchronySubspace ℝ P := by
  intro i j hij
  have hji : P.cls j = -P.cls i := by linarith
  simp only [antiSyncProjScalar, LinearMap.coe_mk, AddHom.coe_mk, hij, neg_neg]
  ring

private lemma antiSyncProjScalar_eq_self {P : MatchedPartition V} {x : V → ℝ}
    (hx : x ∈ antiSynchronySubspace ℝ P) : antiSyncProjScalar P x = x := by
  funext i
  have hcard1 : ((P.part (P.cls i)).card : ℝ) ≠ 0 := by
    have hpos : 0 < (P.part (P.cls i)).card :=
      Finset.card_pos.mpr ⟨i, (P.mem_part_iff (P.cls i) i).mpr rfl⟩
    exact_mod_cast ne_of_gt hpos
  have hcard2 : ((P.part (-P.cls i)).card : ℝ) ≠ 0 := by
    have hne : (P.part (-P.cls i)).Nonempty :=
      (P.part_neg_nonempty_iff (P.cls i)).mpr ⟨i, (P.mem_part_iff (P.cls i) i).mpr rfl⟩
    exact_mod_cast ne_of_gt (Finset.card_pos.mpr hne)
  have hsum1 : ∑ k ∈ P.part (P.cls i), x k = (P.part (P.cls i)).card * x i := by
    calc ∑ k ∈ P.part (P.cls i), x k
        = ∑ _k ∈ P.part (P.cls i), x i :=
          Finset.sum_congr rfl fun k hk ↦
            mem_antiSynchronySubspace_eq_of_cls_eq hx ((P.mem_part_iff (P.cls i) k).mp hk)
      _ = (P.part (P.cls i)).card * x i := by simp
  have hsum2 : ∑ k ∈ P.part (-P.cls i), x k = (P.part (-P.cls i)).card * (-x i) := by
    calc ∑ k ∈ P.part (-P.cls i), x k
        = ∑ _k ∈ P.part (-P.cls i), (-x i) :=
          Finset.sum_congr rfl fun k hk ↦
            hx k i ((P.mem_part_iff (-P.cls i) k).mp hk)
      _ = (P.part (-P.cls i)).card * (-x i) := by simp
  simp only [antiSyncProjScalar, LinearMap.coe_mk, AddHom.coe_mk, hsum1, hsum2,
    mul_div_cancel_left₀ _ hcard1, mul_div_cancel_left₀ _ hcard2]
  ring

private noncomputable def pendulumAntiSyncProj (P : MatchedPartition V) :
    ((V → ℝ) × (V → ℝ)) →L[ℝ] ((V → ℝ) × (V → ℝ)) :=
  (LinearMap.prodMap (antiSyncProjScalar P) (antiSyncProjScalar P)).toContinuousLinearMap

private lemma pendulumAntiSyncProj_mem (P : MatchedPartition V) (z : (V → ℝ) × (V → ℝ)) :
    pendulumAntiSyncProj P z ∈ pendulumAntiSynchronySubspace P := by
  rw [mem_pendulumAntiSynchronySubspace_iff]
  intro i j hij
  exact ⟨antiSyncProjScalar_mem P z.1 i j hij, antiSyncProjScalar_mem P z.2 i j hij⟩

private lemma pendulumAntiSyncProj_eq_self {P : MatchedPartition V} {z : (V → ℝ) × (V → ℝ)}
    (hz : z ∈ pendulumAntiSynchronySubspace P) : pendulumAntiSyncProj P z = z := by
  have hz1 : z.1 ∈ antiSynchronySubspace ℝ P := fun i j hij ↦
    ((mem_pendulumAntiSynchronySubspace_iff.mp hz) i j hij).1
  have hz2 : z.2 ∈ antiSynchronySubspace ℝ P := fun i j hij ↦
    ((mem_pendulumAntiSynchronySubspace_iff.mp hz) i j hij).2
  apply Prod.ext
  · exact antiSyncProjScalar_eq_self hz1
  · exact antiSyncProjScalar_eq_self hz2

/-- Flow invariance of `pendulumAntiSynchronySubspace P` under the coupled-pendula ODE: if `P` is
an odd-balanced matched partition of `Γ` and an orbit `γ` starts in
`pendulumAntiSynchronySubspace P` at `t = 0`, then `γ t ∈ pendulumAntiSynchronySubspace P` for
all `t : ℝ`. -/
theorem IsOddBalanced.isOrbit_mem_pendulumAntiSynchronySubspace {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] {P : MatchedPartition V} (hP : IsOddBalanced Γ P)
    {G : DiffusiveInteraction} {κ : ℝ} {γ : ℝ → (V → ℝ) × (V → ℝ)}
    (hγ : IsOrbit Γ G κ γ) (hγ0 : γ 0 ∈ pendulumAntiSynchronySubspace P) :
    ∀ t : ℝ, γ t ∈ pendulumAntiSynchronySubspace P := by
  let proj := pendulumAntiSyncProj P
  let Q : ((V → ℝ) × (V → ℝ)) →L[ℝ] ((V → ℝ) × (V → ℝ)) :=
    ContinuousLinearMap.id ℝ ((V → ℝ) × (V → ℝ)) - proj
  have hQ_zero : ∀ z ∈ pendulumAntiSynchronySubspace P, Q z = 0 := fun z hz ↦ by
    simp [Q, proj, pendulumAntiSyncProj_eq_self hz]
  have hmem_of_Q : ∀ z, Q z = 0 → z ∈ pendulumAntiSynchronySubspace P := fun z hz ↦ by
    have hzeq : z = proj z := sub_eq_zero.mp hz
    rw [hzeq]
    exact pendulumAntiSyncProj_mem P z
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hvanish : ∀ (σ : ℝ) (T : ℝ), (σ = 1 ∨ σ = -1) → 0 ≤ T →
      Q (γ (σ * T)) = 0 := by
    intro σ T hσ hT
    let f : ℝ → (V → ℝ) × (V → ℝ) := fun s ↦ Q (γ (σ * s))
    let f' : ℝ → (V → ℝ) × (V → ℝ) := fun s ↦ σ • Q (vectorField Γ G κ (γ (σ * s)))
    let S : Set ((V → ℝ) × (V → ℝ)) :=
      (γ '' ((fun s ↦ σ * s) '' Set.Icc 0 T)) ∪
        ((proj ∘ γ) '' ((fun s ↦ σ * s) '' Set.Icc 0 T))
    have hcompS : IsCompact S := by
      have hI : IsCompact ((fun s ↦ σ * s) '' Set.Icc 0 T) :=
        isCompact_Icc.image (continuous_const.mul continuous_id)
      exact (hI.image hcont).union (hI.image (proj.continuous.comp hcont))
    have hlocOn := (locallyLipschitz_vectorField Γ G κ).locallyLipschitzOn (s := S)
    obtain ⟨K, hK⟩ := hlocOn.exists_lipschitzOnWith_of_compact hcompS
    have hderiv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt f (f' s) (Set.Ici s) s := by
      intro s _
      have hmul : HasDerivAt (fun u : ℝ ↦ σ * u) σ s := by
        simpa using (hasDerivAt_id' s).const_mul σ
      have hγs : HasDerivAt (fun u : ℝ ↦ γ (σ * u)) (σ • vectorField Γ G κ (γ (σ * s))) s :=
        (hγ (σ * s)).scomp s hmul
      have hQs : HasDerivAt f (f' s) s := by
        have hcomp : HasDerivAt (fun u : ℝ ↦ Q (γ (σ * u)))
            (Q (σ • vectorField Γ G κ (γ (σ * s)))) s :=
          HasFDerivAt.comp_hasDerivAt s Q.hasFDerivAt hγs
        simpa only [f, f', map_smul] using hcomp
      exact hQs.hasDerivWithinAt
    have hbound : ∀ s ∈ Set.Ico 0 T, ‖f' s‖ ≤ (‖Q‖ * (K : ℝ)) * ‖f s‖ := by
      intro s hs
      have hsI : σ * s ∈ (fun u ↦ σ * u) '' Set.Icc 0 T :=
        ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩
      have h1 : γ (σ * s) ∈ S := Or.inl ⟨σ * s, hsI, rfl⟩
      have h2 : proj (γ (σ * s)) ∈ S := Or.inr ⟨σ * s, hsI, rfl⟩
      have hvfProj : Q (vectorField Γ G κ (proj (γ (σ * s)))) = 0 :=
        hQ_zero _ (hP.mapsTo_vectorField G κ (pendulumAntiSyncProj_mem P (γ (σ * s))))
      have hσ_abs : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hdiff : Q (vectorField Γ G κ (γ (σ * s))) =
          Q (vectorField Γ G κ (γ (σ * s)) - vectorField Γ G κ (proj (γ (σ * s)))) := by
        rw [map_sub, hvfProj, sub_zero]
      have hlip : ‖vectorField Γ G κ (γ (σ * s)) - vectorField Γ G κ (proj (γ (σ * s)))‖ ≤
          (K : ℝ) * ‖γ (σ * s) - proj (γ (σ * s))‖ := by
        simpa [dist_eq_norm] using hK.dist_le_mul _ h1 _ h2
      calc ‖f' s‖
          = ‖Q (vectorField Γ G κ (γ (σ * s)))‖ := by
            simp only [f', norm_smul, hσ_abs, one_mul]
        _ = ‖Q (vectorField Γ G κ (γ (σ * s)) - vectorField Γ G κ (proj (γ (σ * s))))‖ := by
            rw [hdiff]
        _ ≤ ‖Q‖ * ‖vectorField Γ G κ (γ (σ * s)) - vectorField Γ G κ (proj (γ (σ * s)))‖ :=
            Q.le_opNorm _
        _ ≤ ‖Q‖ * ((K : ℝ) * ‖γ (σ * s) - proj (γ (σ * s))‖) :=
            mul_le_mul_of_nonneg_left hlip (norm_nonneg Q)
        _ = (‖Q‖ * (K : ℝ)) * ‖f s‖ := by
            have hQf : f s = γ (σ * s) - proj (γ (σ * s)) := rfl
            rw [hQf, mul_assoc]
    have hcontf : ContinuousOn f (Set.Icc 0 T) :=
      (Q.continuous.comp (hcont.comp (continuous_const.mul continuous_id))).continuousOn
    have hf0 : f 0 = 0 := by
      simpa [f] using hQ_zero (γ 0) hγ0
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcontf hderiv hf0 hbound
      T ⟨hT, le_rfl⟩
  intro t
  refine hmem_of_Q (γ t) ?_
  rcases le_total 0 t with ht | ht
  · simpa using hvanish 1 t (Or.inl rfl) ht
  · have h := hvanish (-1) (-t) (Or.inr rfl) (neg_nonneg.mpr ht)
    simpa using h

/-- Even monomial diffusive interaction potential $G(x, y) = x^{2r + 2}$. -/
private noncomputable def evenPowInteraction (r : ℕ) : DiffusiveInteraction where
  toFun z := z.1 ^ (2 * r + 2)
  analytic := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ).pow (2 * r + 2)
  even_fst x _ := by
    change (-x) ^ (2 * r + 2) = x ^ (2 * r + 2)
    exact Even.neg_pow ⟨r + 1, by ring⟩ x
  even_snd _ _ := rfl
  nonneg x _ := by
    change 0 ≤ x ^ (2 * r + 2)
    have h : x ^ (2 * r + 2) = (x ^ (r + 1)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rw [h]; exact sq_nonneg _

private lemma evenPowInteraction_partialX (r : ℕ) (x y : ℝ) :
    (evenPowInteraction r).partialX x y = ((2 * r + 2 : ℕ) : ℝ) * x ^ (2 * r + 1) := by
  have h : HasDerivAt (fun u : ℝ ↦ u ^ (2 * r + 2))
      (((2 * r + 2 : ℕ) : ℝ) * x ^ (2 * r + 1)) x := by
    simpa using hasDerivAt_pow (2 * r + 2) x
  exact h.deriv

/-- Necessity of odd-balance directly for the coupled-pendula vector field: if
`pendulumAntiSynchronySubspace P` is invariant under `vectorField Γ G κ` for every diffusive
interaction potential `G` and every coupling strength `κ > 0`, then `P` is odd-balanced on `Γ`. -/
theorem isOddBalanced_of_mapsTo_all_pendulum_vectorField {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {P : MatchedPartition V}
    (hinv : ∀ (G : DiffusiveInteraction) (κ : ℝ), 0 < κ →
      ∀ z ∈ pendulumAntiSynchronySubspace P,
        vectorField Γ G κ z ∈ pendulumAntiSynchronySubspace P) :
    IsOddBalanced Γ P := by
  refine isOddBalanced_of_mapsTo_oddMonomial fun r x hx ↦ ?_
  have hz : (x, (0 : V → ℝ)) ∈ pendulumAntiSynchronySubspace P := by
    rw [mem_pendulumAntiSynchronySubspace_iff]
    intro i j hij
    exact ⟨hx i j hij, by simp⟩
  have hκpos : (0 : ℝ) < ((2 * r + 2 : ℕ) : ℝ)⁻¹ := by positivity
  have hmap := hinv (evenPowInteraction r) ((2 * r + 2 : ℕ) : ℝ)⁻¹ hκpos (x, 0) hz
  have hmemP := (mem_pendulumAntiSynchronySubspace_iff.mp hmap)
  have hcne : ((2 * r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hvfP : ∀ i : V,
      vectorFieldP Γ (evenPowInteraction r) ((2 * r + 2 : ℕ) : ℝ)⁻¹ (x, 0) i =
        -Real.sin (x i) - oddDiffVectorField Γ (fun _ ↦ 0) (fun u ↦ u ^ (2 * r + 1)) x i := by
    intro i
    rw [oddDiffVectorField_apply, zero_add, vectorFieldP_def]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · dsimp only
      rw [evenPowInteraction_partialX, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
    · simp
  intro i j hij
  have hijP : vectorFieldP Γ (evenPowInteraction r) ((2 * r + 2 : ℕ) : ℝ)⁻¹ (x, 0) i =
      -vectorFieldP Γ (evenPowInteraction r) ((2 * r + 2 : ℕ) : ℝ)⁻¹ (x, 0) j := (hmemP i j hij).2
  rw [hvfP i, hvfP j, hx i j hij, Real.sin_neg] at hijP
  linarith

end FiniteInvariance

end PendulumAntiSynchrony

/-! ### Centre of mass coordinates and equations of motion -/

section CenterOfMass

variable {V : Type*} [Fintype V]

/-- Centre of mass position coordinate $\bar{q} = \frac{1}{|V|} \sum_{i \in V} q_i$. -/
noncomputable def centerOfMassQ (q : V → ℝ) : ℝ :=
  (∑ i : V, q i) / (Fintype.card V : ℝ)

/-- Centre of mass momentum coordinate $\bar{p} = \frac{1}{|V|} \sum_{i \in V} p_i$. -/
noncomputable def centerOfMassP (p : V → ℝ) : ℝ :=
  (∑ i : V, p i) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2408_02352.centerOfMassQ`. -/
lemma centerOfMassQ_def (q : V → ℝ) :
    centerOfMassQ q = (∑ i : V, q i) / (Fintype.card V : ℝ) := rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.centerOfMassP`. -/
lemma centerOfMassP_def (p : V → ℝ) :
    centerOfMassP p = (∑ i : V, p i) / (Fintype.card V : ℝ) := rfl

@[simp]
lemma centerOfMassQ_zero : centerOfMassQ (0 : V → ℝ) = 0 := by simp [centerOfMassQ_def]

@[simp]
lemma centerOfMassP_zero : centerOfMassP (0 : V → ℝ) = 0 := by simp [centerOfMassP_def]

/-- Antisymmetric cancellation of the momentum-coupling sum over all ordered adjacent pairs. -/
theorem sum_adj_partialY_eq_zero (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (q p : V → ℝ) :
    (∑ i : V, ∑ j : V, if Γ.Adj i j then G.partialY (q i - q j) (p i - p j) else 0) = 0 := by
  have hneg :
      (∑ i : V, ∑ j : V, if Γ.Adj i j then G.partialY (q i - q j) (p i - p j) else 0) =
        -(∑ i : V, ∑ j : V, if Γ.Adj i j then G.partialY (q i - q j) (p i - p j) else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : Γ.Adj i j
    · have hji : Γ.Adj j i := Γ.adj_symm hij
      simp only [hij, hji, ↓reduceIte]
      have h := G.partialY_neg (q i - q j) (p i - p j)
      simpa [neg_sub] using h
    · have hji : ¬Γ.Adj j i := fun h ↦ hij (Γ.adj_symm h)
      simp [hij, hji]
  linarith

/-- Antisymmetric cancellation of the position-coupling sum over all ordered adjacent pairs. -/
theorem sum_adj_partialX_eq_zero (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (q p : V → ℝ) :
    (∑ i : V, ∑ j : V, if Γ.Adj i j then G.partialX (q i - q j) (p i - p j) else 0) = 0 := by
  have hneg :
      (∑ i : V, ∑ j : V, if Γ.Adj i j then G.partialX (q i - q j) (p i - p j) else 0) =
        -(∑ i : V, ∑ j : V, if Γ.Adj i j then G.partialX (q i - q j) (p i - p j) else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : Γ.Adj i j
    · have hji : Γ.Adj j i := Γ.adj_symm hij
      simp only [hij, hji, ↓reduceIte]
      have h := G.partialX_neg (q i - q j) (p i - p j)
      simpa [neg_sub] using h
    · have hji : ¬Γ.Adj j i := fun h ↦ hij (Γ.adj_symm h)
      simp [hij, hji]
  linarith

/-- Equations of motion for the centre of mass along any orbit:
$\dot{\bar{q}} = \bar{p}$, $\dot{\bar{p}} = -\frac{1}{|V|}\sum_i \sin q_i$, and the
second-order form $\ddot{\bar{q}} = -\frac{1}{|V|}\sum_i \sin q_i$. -/
theorem hasDerivAt_centerOfMass_of_isOrbit {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {G : DiffusiveInteraction} {κ : ℝ} {γ : ℝ → (V → ℝ) × (V → ℝ)}
    (hγ : IsOrbit Γ G κ γ) (t : ℝ) :
    HasDerivAt (fun s ↦ centerOfMassQ (γ s).1) (centerOfMassP (γ t).2) t ∧
    HasDerivAt (fun s ↦ centerOfMassP (γ s).2)
      (-(∑ i : V, Real.sin ((γ t).1 i)) / (Fintype.card V : ℝ)) t ∧
    HasDerivAt (deriv (fun s ↦ centerOfMassQ (γ s).1))
      (-(∑ i : V, Real.sin ((γ t).1 i)) / (Fintype.card V : ℝ)) t := by
  have hQ_all : ∀ s : ℝ,
      HasDerivAt (fun u ↦ centerOfMassQ (γ u).1) (centerOfMassP (γ s).2) s := by
    intro s
    have hq : ∀ i : V, HasDerivAt (fun u ↦ (γ u).1 i) (vectorFieldQ Γ G κ (γ s) i) s :=
      fun i ↦ (hasDerivAt_pi.mp (hγ s).fst) i
    have hsum :=
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hq i).div_const (Fintype.card V : ℝ)
    have hval : (∑ i : V, vectorFieldQ Γ G κ (γ s) i) / (Fintype.card V : ℝ) =
        centerOfMassP (γ s).2 := by
      have hcancel := sum_adj_partialY_eq_zero Γ G (γ s).1 (γ s).2
      simp_rw [vectorFieldQ_def]
      rw [centerOfMassP_def, Finset.sum_add_distrib, ← Finset.mul_sum, hcancel, mul_zero, add_zero]
    rwa [hval] at hsum
  have hP : HasDerivAt (fun u ↦ centerOfMassP (γ u).2)
      (-(∑ i : V, Real.sin ((γ t).1 i)) / (Fintype.card V : ℝ)) t := by
    have hp : ∀ i : V, HasDerivAt (fun u ↦ (γ u).2 i) (vectorFieldP Γ G κ (γ t) i) t :=
      fun i ↦ (hasDerivAt_pi.mp (hγ t).snd) i
    have hsum :=
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hp i).div_const (Fintype.card V : ℝ)
    have hval : (∑ i : V, vectorFieldP Γ G κ (γ t) i) / (Fintype.card V : ℝ) =
        -(∑ i : V, Real.sin ((γ t).1 i)) / (Fintype.card V : ℝ) := by
      have hcancel := sum_adj_partialX_eq_zero Γ G (γ t).1 (γ t).2
      simp_rw [vectorFieldP_def]
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hcancel, mul_zero,
        sub_zero]
    rwa [hval] at hsum
  have hderiv_eq : deriv (fun u ↦ centerOfMassQ (γ u).1) = fun u ↦ centerOfMassP (γ u).2 := by
    funext s
    exact (hQ_all s).deriv
  refine ⟨hQ_all t, hP, ?_⟩
  rwa [hderiv_eq]

/-! ### Centre of mass on anti-synchrony subspaces -/

/-- On a connected graph, an odd-balanced matched partition forces the centre of mass and its
momentum derivative to vanish throughout `pendulumAntiSynchronySubspace P`, and hence along every
orbit starting in `pendulumAntiSynchronySubspace P`. -/
theorem centerOfMass_eq_zero_of_isOddBalanced_connected {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {P : MatchedPartition V} (hconn : Γ.Connected) (hP : IsOddBalanced Γ P) :
    (∀ z ∈ pendulumAntiSynchronySubspace P,
      centerOfMassQ z.1 = 0 ∧ centerOfMassP z.2 = 0 ∧
        -(∑ i : V, Real.sin (z.1 i)) / (Fintype.card V : ℝ) = 0) ∧
    (∀ (G : DiffusiveInteraction) (κ : ℝ) (γ : ℝ → (V → ℝ) × (V → ℝ)),
      IsOrbit Γ G κ γ → γ 0 ∈ pendulumAntiSynchronySubspace P →
        ∀ t : ℝ, centerOfMassQ (γ t).1 = 0 ∧ centerOfMassP (γ t).2 = 0) := by
  have hstate : ∀ z ∈ pendulumAntiSynchronySubspace P,
      centerOfMassQ z.1 = 0 ∧ centerOfMassP z.2 = 0 ∧
        -(∑ i : V, Real.sin (z.1 i)) / (Fintype.card V : ℝ) = 0 := by
    intro z hz
    have hz1 : z.1 ∈ antiSynchronySubspace ℝ P := fun i j hij ↦
      ((mem_pendulumAntiSynchronySubspace_iff.mp hz) i j hij).1
    have hz2 : z.2 ∈ antiSynchronySubspace ℝ P := fun i j hij ↦
      ((mem_pendulumAntiSynchronySubspace_iff.mp hz) i j hij).2
    have hsin : (fun i ↦ Real.sin (z.1 i)) ∈ antiSynchronySubspace ℝ P := by
      intro i j hij
      dsimp only
      rw [hz1 i j hij, Real.sin_neg]
    have hq0 : ∑ i : V, z.1 i = 0 := hP.sum_eq_zero_of_connected hconn hz1
    have hp0 : ∑ i : V, z.2 i = 0 := hP.sum_eq_zero_of_connected hconn hz2
    have hsin0 : ∑ i : V, Real.sin (z.1 i) = 0 := hP.sum_eq_zero_of_connected hconn hsin
    refine ⟨?_, ?_, ?_⟩
    · simp [centerOfMassQ, hq0]
    · simp [centerOfMassP, hp0]
    · simp [hsin0]
  refine ⟨hstate, fun G κ γ hγ hγ0 t ↦ ?_⟩
  have hmem := hP.isOrbit_mem_pendulumAntiSynchronySubspace hγ hγ0 t
  exact ⟨(hstate (γ t) hmem).1, (hstate (γ t) hmem).2.1⟩

end CenterOfMass

/-- Counterexample on a disconnected 3-vertex graph (`K_2 ⊔ K_1`) with an odd-balanced matched
partition (`cls = ![1, 1, -1]`): there exists a state in `pendulumAntiSynchronySubspace` whose
centre-of-mass position and acceleration are both nonzero, showing connectedness is necessary. -/
theorem disconnected_centerOfMass_nonzero_counterexample :
    ¬ disconnectedCounterexampleGraph.Connected ∧
    IsOddBalanced disconnectedCounterexampleGraph disconnectedCounterexamplePartition ∧
    ∃ z ∈ pendulumAntiSynchronySubspace disconnectedCounterexamplePartition,
      centerOfMassQ z.1 = 1 / 3 ∧ centerOfMassQ z.1 ≠ 0 ∧
      -(∑ i : Fin 3, Real.sin (z.1 i)) / (Fintype.card (Fin 3) : ℝ) = -Real.sin 1 / 3 ∧
      -(∑ i : Fin 3, Real.sin (z.1 i)) / (Fintype.card (Fin 3) : ℝ) ≠ 0 := by
  obtain ⟨hnotconn, hodd, _, _⟩ := disconnected_oddBalanced_unequal_card_counterexample
  refine ⟨hnotconn, hodd, (![1, 1, -1], ![0, 0, 0]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_pendulumAntiSynchronySubspace_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd hij (by decide)
      | (constructor <;> norm_num)
  · simp [centerOfMassQ, Fin.sum_univ_three]
  · simp [centerOfMassQ, Fin.sum_univ_three]
  · simp [Fin.sum_univ_three, Real.sin_neg]
  · have hsin_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hval : -(∑ i : Fin 3, Real.sin ((![1, 1, -1] : Fin 3 → ℝ) i)) /
        (Fintype.card (Fin 3) : ℝ) = -Real.sin 1 / 3 := by
      simp [Fin.sum_univ_three, Real.sin_neg]
    rw [hval]
    linarith

/-! ### Strong-coupling rescaling and harmonic oscillator approximation -/

section StrongCoupling

variable {V : Type*}

/-- Rescaled position coordinates $Q_i = \kappa q_i$. -/
def rescaledQ (κ : ℝ) (q : V → ℝ) : V → ℝ := fun i ↦ κ * q i

/-- Rescaled momentum coordinates $P_i = \kappa p_i$. -/
def rescaledP (κ : ℝ) (p : V → ℝ) : V → ℝ := fun i ↦ κ * p i

/-- Definitional unfolding of `Papers.arxiv_2408_02352.rescaledQ`. -/
lemma rescaledQ_def (κ : ℝ) (q : V → ℝ) : rescaledQ κ q = fun i ↦ κ * q i := rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.rescaledP`. -/
lemma rescaledP_def (κ : ℝ) (p : V → ℝ) : rescaledP κ p = fun i ↦ κ * p i := rfl

@[simp]
lemma rescaledQ_apply (κ : ℝ) (q : V → ℝ) (i : V) : rescaledQ κ q i = κ * q i := rfl

@[simp]
lemma rescaledP_apply (κ : ℝ) (p : V → ℝ) (i : V) : rescaledP κ p i = κ * p i := rfl

/-- Elementary cubic remainder bound for the sine function: $|\sin u - u| \le |u|^3 / 6$ for all
$u \in \mathbb{R}$. -/
theorem abs_sin_sub_self_le (u : ℝ) : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x ∧ x - Real.sin x ≤ x ^ 3 / 6 := by
    intro x hx
    have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y - Real.sin y := fun y hy ↦ by
      have hm : MonotoneOn (fun t ↦ t - Real.sin t) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_id.sub Real.continuous_sin).continuousOn
          (differentiable_id.sub Real.differentiable_sin).differentiableOn
          fun t _ ↦ by
            have hd : HasDerivAt (fun s ↦ s - Real.sin s) (1 - Real.cos t) t :=
              (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
            rw [hd.deriv]; linarith [Real.cos_le_one t]
      simpa using hm (Set.mem_Ici.mpr le_rfl) hy hy
    have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 2 / 2 - (1 - Real.cos y) := fun y hy ↦ by
      have hm : MonotoneOn (fun t ↦ t ^ 2 / 2 - (1 - Real.cos t)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (((continuous_pow 2).div_const 2).sub
            (continuous_const.sub Real.continuous_cos)).continuousOn
          (((differentiable_pow 2).div_const 2).sub
            (differentiable_const _ |>.sub Real.differentiable_cos)).differentiableOn
          fun t ht ↦ by
            have hd : HasDerivAt (fun s ↦ s ^ 2 / 2 - (1 - Real.cos s)) (t - Real.sin t) t := by
              have h := ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).sub
                ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))
              convert h using 1; ring
            rw [hd.deriv]
            rw [interior_Ici] at ht
            exact h1 t (le_of_lt ht)
      simpa using hm (Set.mem_Ici.mpr le_rfl) hy hy
    have h3 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 3 / 6 - (y - Real.sin y) := fun y hy ↦ by
      have hm : MonotoneOn (fun t ↦ t ^ 3 / 6 - (t - Real.sin t)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (((continuous_pow 3).div_const 6).sub
            (continuous_id.sub Real.continuous_sin)).continuousOn
          (((differentiable_pow 3).div_const 6).sub
            (differentiable_id.sub Real.differentiable_sin)).differentiableOn
          fun t ht ↦ by
            have hd : HasDerivAt (fun s ↦ s ^ 3 / 6 - (s - Real.sin s))
                (t ^ 2 / 2 - (1 - Real.cos t)) t := by
              have h := ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).sub
                ((hasDerivAt_id' t).sub (Real.hasDerivAt_sin t))
              convert h using 1; ring
            rw [hd.deriv]
            rw [interior_Ici] at ht
            exact h2 t (le_of_lt ht)
      simpa using hm (Set.mem_Ici.mpr le_rfl) hy hy
    exact ⟨h1 x hx, sub_nonneg.mp (h3 x hx)⟩
  rcases le_total 0 u with hu | hu
  · obtain ⟨hlo, hhi⟩ := hnonneg u hu
    rw [abs_sub_comm, abs_of_nonneg hlo, abs_of_nonneg hu]
    exact hhi
  · obtain ⟨hlo, hhi⟩ := hnonneg (-u) (neg_nonneg.mpr hu)
    have hrew : Real.sin u - u = -u - Real.sin (-u) := by rw [Real.sin_neg]; ring
    rw [hrew, abs_of_nonneg hlo, abs_of_nonpos hu]
    exact hhi

section FiniteStrongCoupling

variable [Fintype V]

/-- Exact rescaled centre-of-mass ODEs for $Q_i = \kappa q_i$, $P_i = \kappa p_i$ with
$\mu = \kappa^{-1}$ ($\kappa \neq 0$):
$\dot{\bar{Q}} = \bar{P}$ and $\dot{\bar{P}} = -\frac{1}{\mu |V|} \sum_i \sin(\mu Q_i)$. -/
theorem hasDerivAt_rescaled_centerOfMass_of_isOrbit {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {G : DiffusiveInteraction} {κ : ℝ} (hκ : κ ≠ 0) {γ : ℝ → (V → ℝ) × (V → ℝ)}
    (hγ : IsOrbit Γ G κ γ) (t : ℝ) :
    HasDerivAt (fun s ↦ centerOfMassQ (rescaledQ κ (γ s).1))
      (centerOfMassP (rescaledP κ (γ t).2)) t ∧
    HasDerivAt (fun s ↦ centerOfMassP (rescaledP κ (γ s).2))
      (-(∑ i : V, Real.sin (κ⁻¹ * rescaledQ κ (γ t).1 i)) / (κ⁻¹ * (Fintype.card V : ℝ))) t := by
  obtain ⟨hQ, hP, _⟩ := hasDerivAt_centerOfMass_of_isOrbit hγ t
  have hQeq : (fun s ↦ centerOfMassQ (rescaledQ κ (γ s).1)) =
      fun s ↦ κ * centerOfMassQ (γ s).1 := by
    funext s
    simp only [centerOfMassQ, rescaledQ, ← Finset.mul_sum, mul_div_assoc]
  have hPeq : (fun s ↦ centerOfMassP (rescaledP κ (γ s).2)) =
      fun s ↦ κ * centerOfMassP (γ s).2 := by
    funext s
    simp only [centerOfMassP, rescaledP, ← Finset.mul_sum, mul_div_assoc]
  constructor
  · rw [hQeq]
    have h1 := hQ.const_mul κ
    have hval : κ * centerOfMassP (γ t).2 = centerOfMassP (rescaledP κ (γ t).2) :=
      (congrFun hPeq t).symm
    rwa [hval] at h1
  · rw [hPeq]
    have h1 := hP.const_mul κ
    have hval : κ * (-(∑ i : V, Real.sin ((γ t).1 i)) / (Fintype.card V : ℝ)) =
        -(∑ i : V, Real.sin (κ⁻¹ * rescaledQ κ (γ t).1 i)) / (κ⁻¹ * (Fintype.card V : ℝ)) := by
      have harg : ∀ i : V, κ⁻¹ * rescaledQ κ (γ t).1 i = (γ t).1 i := fun i ↦ by
        simp [rescaledQ, inv_mul_cancel_left₀ hκ]
      simp_rw [harg]
      field_simp [hκ]
    rwa [hval] at h1

/-- Quantitative harmonic-oscillator error bound for the rescaled centre-of-mass acceleration:
$\left|-\frac{1}{\mu |V|} \sum_i \sin(\mu Q_i) - (-\bar{Q})\right|
\le \mu^2 \cdot \frac{1}{6 |V|} \sum_i |Q_i|^3$ for all $\mu \neq 0$. -/
theorem rescaled_centerOfMass_harmonic_error_le [Nonempty V] (Q : V → ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    |-(∑ i : V, Real.sin (μ * Q i)) / (μ * (Fintype.card V : ℝ)) - (-centerOfMassQ Q)| ≤
      μ ^ 2 * ((∑ i : V, |Q i| ^ 3) / (6 * (Fintype.card V : ℝ))) := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hNne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hNpos
  have hdiff :
      -(∑ i : V, Real.sin (μ * Q i)) / (μ * (Fintype.card V : ℝ)) - (-centerOfMassQ Q) =
        -(∑ i : V, (Real.sin (μ * Q i) - μ * Q i)) / (μ * (Fintype.card V : ℝ)) := by
    rw [centerOfMassQ, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hμ, hNne]
    ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hNpos]
  have hsum :
      |∑ i : V, (Real.sin (μ * Q i) - μ * Q i)| ≤
        |μ| ^ 3 * (∑ i : V, |Q i| ^ 3) / 6 := by
    calc |∑ i : V, (Real.sin (μ * Q i) - μ * Q i)|
        ≤ ∑ i : V, |Real.sin (μ * Q i) - μ * Q i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : V, |μ * Q i| ^ 3 / 6 :=
          Finset.sum_le_sum fun i _ ↦ abs_sin_sub_self_le (μ * Q i)
      _ = |μ| ^ 3 * (∑ i : V, |Q i| ^ 3) / 6 := by
          simp_rw [abs_mul, mul_pow, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hden : 0 < |μ| * (Fintype.card V : ℝ) := mul_pos (abs_pos.mpr hμ) hNpos
  calc |∑ i : V, (Real.sin (μ * Q i) - μ * Q i)| / (|μ| * (Fintype.card V : ℝ))
      ≤ (|μ| ^ 3 * (∑ i : V, |Q i| ^ 3) / 6) / (|μ| * (Fintype.card V : ℝ)) :=
        div_le_div_of_nonneg_right hsum (le_of_lt hden)
    _ = μ ^ 2 * ((∑ i : V, |Q i| ^ 3) / (6 * (Fintype.card V : ℝ))) := by
        have hμabs : |μ| ≠ 0 := abs_ne_zero.mpr hμ
        field_simp [hμabs, hNne]
        rw [sq_abs, mul_comm]

/-- Asymptotic form of the strong-coupling harmonic approximation as $\mu = \kappa^{-1} \to 0$:
the remainder in $\dot{\bar{P}} = -\bar{Q} + R(\mu, Q)$ is $O(\mu^2)$, and in particular
$O(\mu)$. -/
theorem rescaled_centerOfMass_harmonic_isBigO [Nonempty V] (Q : V → ℝ) :
    (fun μ : ℝ ↦
      -(∑ i : V, Real.sin (μ * Q i)) / (μ * (Fintype.card V : ℝ)) - (-centerOfMassQ Q))
        =O[nhdsWithin 0 {0}ᶜ] (fun μ : ℝ ↦ μ ^ 2) ∧
    (fun μ : ℝ ↦
      -(∑ i : V, Real.sin (μ * Q i)) / (μ * (Fintype.card V : ℝ)) - (-centerOfMassQ Q))
        =O[nhdsWithin 0 {0}ᶜ] (fun μ : ℝ ↦ μ) := by
  have hO2 :
      (fun μ : ℝ ↦
        -(∑ i : V, Real.sin (μ * Q i)) / (μ * (Fintype.card V : ℝ)) - (-centerOfMassQ Q))
          =O[nhdsWithin 0 {0}ᶜ] (fun μ : ℝ ↦ μ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound ((∑ i : V, |Q i| ^ 3) / (6 * (Fintype.card V : ℝ))) ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have hμ0 : μ ≠ 0 := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hμ
    have hle := rescaled_centerOfMass_harmonic_error_le Q hμ0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg μ)]
    exact hle.trans_eq (mul_comm _ _)
  refine ⟨hO2, hO2.trans ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have hball : Metric.ball (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  filter_upwards [hball] with μ hμ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hμ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul, sq]
  exact mul_le_of_le_one_left (abs_nonneg μ) (le_of_lt hμ)

/-- Uniform strong-coupling harmonic error bound along bounded rescaled trajectories: whenever
$\|Q(t)\| \le R$ (i.e., $|Q_i(t)| \le R$ for all $i$), the acceleration remainder is uniformly
bounded by $\mu^2 R^3 / 6$. -/
theorem rescaled_centerOfMass_harmonic_error_le_of_norm_le [Nonempty V] {Q : V → ℝ} {R μ : ℝ}
    (hQ : ‖Q‖ ≤ R) (hμ : μ ≠ 0) :
    |-(∑ i : V, Real.sin (μ * Q i)) / (μ * (Fintype.card V : ℝ)) - (-centerOfMassQ Q)| ≤
      μ ^ 2 * R ^ 3 / 6 := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hNne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hNpos
  have hsum : ∑ i : V, |Q i| ^ 3 ≤ (Fintype.card V : ℝ) * R ^ 3 := by
    calc ∑ i : V, |Q i| ^ 3
        ≤ ∑ _i : V, R ^ 3 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |Q i| ≤ R := le_trans (norm_le_pi_norm Q i) hQ
          exact pow_le_pow_left₀ (abs_nonneg _) hi 3
      _ = (Fintype.card V : ℝ) * R ^ 3 := by simp
  calc |-(∑ i : V, Real.sin (μ * Q i)) / (μ * (Fintype.card V : ℝ)) - (-centerOfMassQ Q)|
      ≤ μ ^ 2 * ((∑ i : V, |Q i| ^ 3) / (6 * (Fintype.card V : ℝ))) :=
        rescaled_centerOfMass_harmonic_error_le Q hμ
    _ ≤ μ ^ 2 * (((Fintype.card V : ℝ) * R ^ 3) / (6 * (Fintype.card V : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by positivity)) (sq_nonneg μ)
    _ = μ ^ 2 * R ^ 3 / 6 := by
        field_simp [hNne]

end FiniteStrongCoupling

end StrongCoupling

end Papers.arxiv_2408_02352

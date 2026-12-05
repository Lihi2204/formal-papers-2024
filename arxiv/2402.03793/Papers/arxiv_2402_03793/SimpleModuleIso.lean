module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanu Bera, Sugata Mandal, Soumendu Nandy,
   "Quantum Heisenberg Enveloping Algebra", arXiv:2402.03793, https://arxiv.org/abs/2402.03793.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2402_03793.SimpleModules
public import Papers.arxiv_2402_03793.SimpleModuleV3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Isomorphism Classification of Simple $z, \theta$-Torsionfree $\mathcal{H}_{p,q}$-Modules

This module formalizes Section 7 of Bera, Mandal, and Nandy (*Quantum Heisenberg Enveloping
Algebras at roots of unity*, `arXiv:2402.03793v1`) in Lean with standard axioms:
- Pairwise non-isomorphism between $\mathcal{V}_1$, $\mathcal{V}_2$, and $\mathcal{V}_3$
  (`qhV1_not_iso_qhV2`, `qhV1_not_iso_qhV3`, `qhV2_not_iso_qhV3`).
- Isomorphism criteria for $\mathcal{V}_1$ (Proposition 7.1, `qhV1_iso_iff`) and $\mathcal{V}_3$
  (Proposition 7.3, `qhV3_iso_iff`).
- An explicit counterexample over $\overline{\mathbb{F}}_5$ (`AlgebraicClosure (ZMod 5)`,
  `erratum_v2_iso_counterexample`) showing Proposition 7.2 omits shifts
  $j < \mathrm{lcm}(m, n)$ with $(pq)^j = 1$ when $\mathrm{ord}(pq) < \mathrm{lcm}(m, n)$,
  together with the sharp repaired characterization `qhV2_iso_iff` and the conditional recovery
  `qhV2_iso_iff_of_orderOf_eq_lcm`.

## Formalization Notes

Proposition 7.2 asserts $\mathcal{V}_2(\mu, \lambda) \cong
\mathcal{V}_2(\mu', \lambda') \iff \mu^l = (\mu')^l \land \lambda = \lambda'$. When
$\mathrm{ord}(pq) < l = \mathrm{lcm}(m, n)$, $[j]_{p,q} = 0$ also holds for nonzero multiples $j$
of $\mathrm{ord}(pq)$, yielding additional isomorphisms whenever $(pq)^j = 1$ and
$\lambda = q^j \lambda'$.
-/

public noncomputable section

namespace Papers.arxiv_2402_03793

/-! ### 1. Private transport, shift, and eigenbasis isomorphism helpers -/

section IsoHelpers

private lemma pqNumber_add_of_mul_pow_eq_one {k : Type*} [Field k] {p q : k} (hp₀ : p ≠ 0)
    (hpq : p * q ≠ 1) {j : ℕ} (hj : (p * q) ^ j = 1) (i : ℕ) :
    pqNumber p q (j + i) = q ^ j * pqNumber p q i := by
  have hqj : q ^ j = (p⁻¹) ^ j := by
    apply mul_left_cancel₀ (pow_ne_zero j hp₀)
    rw [← mul_pow, hj, ← mul_pow, mul_inv_cancel₀ hp₀, one_pow]
  rw [pqNumber_eq_div hp₀ hpq, pqNumber_eq_div hp₀ hpq, mul_div_assoc', mul_sub, pow_add,
    hqj, ← pow_add]

private lemma isElemRightTorsion_linearEquiv_iff {A M N : Type*} [Ring A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module Aᵐᵒᵖ N] (a : A) (e : M ≃ₗ[Aᵐᵒᵖ] N) :
    IsElemRightTorsion a M ↔ IsElemRightTorsion a N := by
  simp only [isElemRightTorsion_iff]
  refine ⟨fun h n ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h (e.symm n); refine ⟨i, ?_⟩
    have h' := congrArg e hi; rwa [map_smul, e.apply_symm_apply, map_zero] at h'
  · obtain ⟨i, hi⟩ := h (e m); exact ⟨i, e.injective (by rw [map_smul, map_zero]; exact hi)⟩

private lemma isEmpty_linearEquiv_of_torsionFree_torsion {A M N : Type*} [Ring A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module Aᵐᵒᵖ N] (a : A) [Nontrivial M]
    (htf : IsElemRightTorsionFree a M) (ht : IsElemRightTorsion a N) :
    IsEmpty (M ≃ₗ[Aᵐᵒᵖ] N) :=
  ⟨fun e ↦ let ⟨m, hm⟩ := exists_ne (0 : M)
    hm (isElemRightTorsionFree_iff.mp htf m
      (isElemRightTorsion_iff.mp ((isElemRightTorsion_linearEquiv_iff a e).mpr ht) m))⟩

private lemma exists_eq_smul_basis_of_linearEquiv {k : Type*} [Field k] {p q : k} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module k V₁] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V₁]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V₁] [AddCommGroup V₂] [Module k V₂]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V₂] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V₂]
    {d : ℕ} (e₂ : V₂ ≃ₗ[k] (Fin d → k)) (α₂ β₂ : Fin d → k)
    (hz : ∀ i, MulOpposite.op (qhZ k p q) • e₂.symm (Pi.single i 1) =
      α₂ i • e₂.symm (Pi.single i 1))
    (ht : ∀ i, MulOpposite.op (qhTheta k p q) • e₂.symm (Pi.single i 1) =
      β₂ i • e₂.symm (Pi.single i 1))
    (hsep : ∀ i j : Fin d, α₂ i = α₂ j → β₂ i = β₂ j → i = j)
    (φ : V₁ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V₂) {v₀ : V₁} (hv₀ : v₀ ≠ 0) {a₀ b₀ : k}
    (hvz : MulOpposite.op (qhZ k p q) • v₀ = a₀ • v₀)
    (hvt : MulOpposite.op (qhTheta k p q) • v₀ = b₀ • v₀) :
    ∃ (j : Fin d) (ξ : k), ξ ≠ 0 ∧ φ v₀ = ξ • e₂.symm (Pi.single j 1) ∧
      a₀ = α₂ j ∧ b₀ = β₂ j := by
  have hk : ∀ (c : k) (v : V₁), φ (c • v) = c • φ v := fun c v ↦ by
    rw [← algebraMap_smul (QuantumHeisenberg k p q)ᵐᵒᵖ, φ.map_smul, algebraMap_smul]
  have hne : e₂ (φ v₀) ≠ 0 := fun h0 ↦ hv₀ (φ.injective (e₂.injective (by simpa using h0)))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have heigen : ∀ {u : QuantumHeisenberg k p q} {γ₀ : k} {γ₂ : Fin d → k},
      MulOpposite.op u • v₀ = γ₀ • v₀ →
      (∀ i, MulOpposite.op u • e₂.symm (Pi.single i 1) = γ₂ i • e₂.symm (Pi.single i 1)) →
      ∀ i : Fin d, e₂ (φ v₀) i ≠ 0 → γ₀ = γ₂ i := fun {u γ₀ γ₂} huv hu i hi ↦ by
    have hlhs : e₂ (MulOpposite.op u • φ v₀) i = γ₀ * e₂ (φ v₀) i := by
      rw [← φ.map_smul, huv, hk, map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_right_cancel₀ hi (hlhs.symm.trans (qhFin_diag_coord e₂ γ₂ hu (φ v₀) i))
  have haj := heigen hvz hz j hj; have hbj := heigen hvt ht j hj
  have huniq : ∀ i : Fin d, i ≠ j → e₂ (φ v₀) i = 0 := fun i hij ↦ by
    by_contra hi
    exact hij (hsep i j ((heigen hvz hz i hi).symm.trans haj)
      ((heigen hvt ht i hi).symm.trans hbj))
  refine ⟨j, e₂ (φ v₀) j, hj, ?_, haj, hbj⟩
  conv_lhs => rw [qhFin_rep e₂ (φ v₀)]
  exact Finset.sum_eq_single j (fun i _ hij ↦ by rw [huniq i hij, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ j) h)

private def qhFinShiftLinearEquiv {k V₁ V₂ : Type*} [Field k] [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] {d : ℕ} (hd : 0 < d) (e₁ : V₁ ≃ₗ[k] (Fin d → k))
    (e₂ : V₂ ≃ₗ[k] (Fin d → k)) (j : ℕ) (w : Fin d → k) (hw : ∀ i, w i ≠ 0) :
    V₁ ≃ₗ[k] V₂ where
  toFun v := e₂.symm (fun t ↦ w ((qhFinPerm hd ^ j).symm t) * e₁ v ((qhFinPerm hd ^ j).symm t))
  invFun v' := e₁.symm (fun i ↦ (w i)⁻¹ * e₂ v' ((qhFinPerm hd ^ j) i))
  left_inv v := by apply e₁.injective; ext i; simp [← mul_assoc, inv_mul_cancel₀ (hw i)]
  right_inv v' := by apply e₂.injective; ext t; simp [← mul_assoc, mul_inv_cancel₀ (hw _)]
  map_add' u v := by apply e₂.injective; ext t; simp [mul_add]
  map_smul' c v := by apply e₂.injective; ext t; simp [mul_left_comm]

private lemma qhFinShiftLinearEquiv_vec {k V₁ V₂ : Type*} [Field k] [AddCommGroup V₁]
    [Module k V₁] [AddCommGroup V₂] [Module k V₂] {d : ℕ} (hd : 0 < d)
    (e₁ : V₁ ≃ₗ[k] (Fin d → k)) (e₂ : V₂ ≃ₗ[k] (Fin d → k)) (j : ℕ) (w : Fin d → k)
    (hw : ∀ i, w i ≠ 0) (i : Fin d) :
    qhFinShiftLinearEquiv hd e₁ e₂ j w hw (e₁.symm (Pi.single i 1)) =
      w i • e₂.symm (Pi.single ((qhFinPerm hd ^ j) i) 1) := by
  apply e₂.injective; ext t
  simp only [qhFinShiftLinearEquiv, LinearEquiv.coe_mk, LinearEquiv.apply_symm_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h1 : (qhFinPerm hd ^ j).symm t = i
  · have h2 : t = (qhFinPerm hd ^ j) i := by rw [← h1, Equiv.apply_symm_apply]
    subst h2; simp
  · have h2 : t ≠ (qhFinPerm hd ^ j) i := fun h ↦ h1 (by rw [h, Equiv.symm_apply_apply])
    simp [h1, h2]

private lemma qhFinShift_act_basis {k V₁ V₂ : Type*} [Field k] {p q : k} [AddCommGroup V₁]
    [Module k V₁] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V₁]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V₁] [AddCommGroup V₂] [Module k V₂]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V₂] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V₂]
    {d : ℕ} (hd : 0 < d) (e₁ : V₁ ≃ₗ[k] (Fin d → k)) (e₂ : V₂ ≃ₗ[k] (Fin d → k))
    (a : QuantumHeisenberg k p q) (j : ℕ) (w : Fin d → k) (hw : ∀ i, w i ≠ 0)
    (f : Fin d → Fin d) (c₁ c₂ : Fin d → k)
    (h1 : ∀ i, MulOpposite.op a • e₁.symm (Pi.single i 1) = c₁ i • e₁.symm (Pi.single (f i) 1))
    (h2 : ∀ i, MulOpposite.op a • e₂.symm (Pi.single i 1) = c₂ i • e₂.symm (Pi.single (f i) 1))
    (hcomm : ∀ i, (qhFinPerm hd ^ j) (f i) = f ((qhFinPerm hd ^ j) i))
    (hc : ∀ i, w (f i) * c₁ i = c₂ ((qhFinPerm hd ^ j) i) * w i) (v : V₁) :
    qhFinShiftLinearEquiv hd e₁ e₂ j w hw (MulOpposite.op a • v) =
      MulOpposite.op a • qhFinShiftLinearEquiv hd e₁ e₂ j w hw v := by
  have hk : ∀ (r : k) (u : V₁),
      qhFinShiftLinearEquiv hd e₁ e₂ j w hw (r • u) =
        r • qhFinShiftLinearEquiv hd e₁ e₂ j w hw u :=
    (qhFinShiftLinearEquiv hd e₁ e₂ j w hw).map_smul
  have hbasis : ∀ i : Fin d,
      qhFinShiftLinearEquiv hd e₁ e₂ j w hw (MulOpposite.op a • e₁.symm (Pi.single i 1)) =
        MulOpposite.op a • qhFinShiftLinearEquiv hd e₁ e₂ j w hw (e₁.symm (Pi.single i 1)) :=
    fun i ↦ by
      rw [h1, hk, qhFinShiftLinearEquiv_vec, qhFinShiftLinearEquiv_vec, qh_op_smul_smul, h2,
        smul_smul, smul_smul, hcomm i, mul_comm (c₁ i), hc i, mul_comm (w i)]
  conv_lhs => rw [qhFin_rep e₁ v, Finset.smul_sum, map_sum]
  conv_rhs => rw [qhFin_rep e₁ v, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [qh_op_smul_smul, hk, hbasis, hk, qh_op_smul_smul]

private lemma qhShift_cyclicNext_comm {k V₁ V₂ : Type*} [Field k] {p q : k} [AddCommGroup V₁]
    [Module k V₁] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V₁]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V₁] [AddCommGroup V₂] [Module k V₂]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V₂] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V₂]
    {d : ℕ} (hd : 0 < d) (e₁ : V₁ ≃ₗ[k] (Fin d → k)) (e₂ : V₂ ≃ₗ[k] (Fin d → k))
    (a : QuantumHeisenberg k p q) (j : ℕ) {μ μ' : k} (hμ : μ ≠ 0) (hμ' : μ' ≠ 0)
    (hμl : μ ^ d = μ' ^ d)
    (h1 : ∀ i, MulOpposite.op a • e₁.symm (Pi.single i 1) =
      μ • e₁.symm (Pi.single (qhFinNext hd i) 1))
    (h2 : ∀ i, MulOpposite.op a • e₂.symm (Pi.single i 1) =
      μ' • e₂.symm (Pi.single (qhFinNext hd i) 1)) (v : V₁) :
    qhFinShiftLinearEquiv hd e₁ e₂ j (fun i ↦ (μ⁻¹ * μ') ^ i.val)
      (fun _ ↦ pow_ne_zero _ (mul_ne_zero (inv_ne_zero hμ) hμ')) (MulOpposite.op a • v) =
      MulOpposite.op a • qhFinShiftLinearEquiv hd e₁ e₂ j (fun i ↦ (μ⁻¹ * μ') ^ i.val)
        (fun _ ↦ pow_ne_zero _ (mul_ne_zero (inv_ne_zero hμ) hμ')) v := by
  refine qhFinShift_act_basis hd e₁ e₂ a j _ _ (qhFinNext hd) (fun _ ↦ μ) (fun _ ↦ μ') h1 h2
    (qhFinPerm_pow_next hd j) (fun i ↦ ?_) v
  by_cases hi : i.val + 1 < d
  · rw [qhFinNext_val_lt hd hi, pow_succ']; field_simp [hμ]
  · have him : i.val + 1 = d := by have := i.isLt; omega
    have h0 : qhFinNext hd i = ⟨0, hd⟩ := qhFinNext_eq_zero hd him
    rw [h0]; change (μ⁻¹ * μ') ^ 0 * μ = μ' * (μ⁻¹ * μ') ^ i.val; rw [pow_zero, one_mul]
    apply mul_left_cancel₀ (pow_ne_zero i.val hμ)
    calc μ ^ i.val * μ = μ ^ (i.val + 1) := (pow_succ μ i.val).symm
      _ = μ' ^ (i.val + 1) := by rw [him, hμl]
      _ = μ ^ i.val * (μ' * (μ⁻¹ * μ') ^ i.val) := by
          rw [mul_pow, inv_pow, mul_comm μ', mul_assoc, ← mul_assoc (μ ^ i.val),
            mul_inv_cancel₀ (pow_ne_zero i.val hμ), one_mul, ← pow_succ]

private lemma qhFin_pow_lcm_eq {k V : Type*} [Field k] {p q : k} {m n : ℕ} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] {e : V ≃ₗ[k] (Fin (Nat.lcm m n) → k)}
    {V' : Type*} [AddCommGroup V'] [Module k V'] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V']
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V'] {e' : V' ≃ₗ[k] (Fin (Nat.lcm m n) → k)}
    (φ : V ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V') (hl : 0 < Nat.lcm m n)
    {a : QuantumHeisenberg k p q} {μ μ' : k}
    (ha : ∀ v : V, MulOpposite.op (a ^ Nat.lcm m n) • v = μ ^ Nat.lcm m n • v)
    (ha' : ∀ v' : V', MulOpposite.op (a ^ Nat.lcm m n) • v' = μ' ^ Nat.lcm m n • v')
    {j : Fin (Nat.lcm m n)} {ξ : k} (hξ : ξ ≠ 0)
    (hφ0 : φ (e.symm (Pi.single ⟨0, hl⟩ 1)) = ξ • e'.symm (Pi.single j 1)) :
    μ ^ Nat.lcm m n = μ' ^ Nat.lcm m n := by
  have hφk : ∀ (c : k) (v : V), φ (c • v) = c • φ v := fun c v ↦ by
    rw [← algebraMap_smul (QuantumHeisenberg k p q)ᵐᵒᵖ, φ.map_smul, algebraMap_smul]
  have hxl := φ.map_smul (MulOpposite.op (a ^ Nat.lcm m n)) (e.symm (Pi.single ⟨0, hl⟩ 1))
  rw [ha, hφk, hφ0, qh_op_smul_smul, ha', smul_smul, smul_smul] at hxl
  have hsub : (ξ * μ ^ Nat.lcm m n - ξ * μ' ^ Nat.lcm m n) • e'.symm (Pi.single j 1) = 0 := by
    rw [sub_smul, mul_comm ξ (μ ^ _), hxl, mul_comm ξ, sub_self]
  rcases smul_eq_zero.mp hsub with hc | hz
  · exact mul_left_cancel₀ hξ (sub_eq_zero.mp hc)
  · exfalso; have h1 := congrArg (fun w ↦ e' w j) hz; simp at h1

private lemma shift_pow_prev_ratio {k : Type*} [Field k] {d : ℕ} (hd : 0 < d) {μ μ' : k}
    (hμ : μ ≠ 0) (hμ' : μ' ≠ 0) (hμl : μ ^ d = μ' ^ d) (i : Fin d) :
    (μ⁻¹ * μ') ^ i.val * μ'⁻¹ = μ⁻¹ * (μ⁻¹ * μ') ^ (qhFinPrev hd i).val := by
  by_cases hi0 : i.val = 0
  · set pv := (qhFinPrev hd i).val
    have hpm : d = pv + 1 := by
      have hpv := qhFinPrev_val_zero hd hi0
      dsimp [pv]; rw [hpv]; omega
    apply mul_left_cancel₀ (pow_ne_zero pv hμ); rw [hi0, pow_zero, one_mul]
    calc μ ^ pv * μ'⁻¹ = μ ^ d * μ⁻¹ * μ'⁻¹ := by rw [hpm, pow_succ]; field_simp [hμ]
      _ = μ' ^ d * μ⁻¹ * μ'⁻¹ := by rw [hμl]
      _ = μ ^ pv * (μ⁻¹ * (μ⁻¹ * μ') ^ pv) := by
          rw [hpm, pow_succ, mul_pow, inv_pow]; field_simp [hμ, hμ']
  · rw [qhFinPrev_val_pos hd (Nat.pos_of_ne_zero hi0)]
    have hi1 : i.val = (i.val - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)).symm
    conv_lhs => rw [hi1, pow_succ]
    field_simp [hμ, hμ']

end IsoHelpers

/-! ### 2. Isomorphisms between simple modules (Section 7 and Erratum #2) -/

section Isomorphisms
variable {k : Type*} [Field k] {p q : k} {m n : ℕ}

/-- No $\mathcal{V}_1(\mu, \lambda, \gamma)$ module is isomorphic to any
$\mathcal{V}_2(\mu', \lambda')$. -/
theorem qhV1_not_iso_qhV2 (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam γ μ' lam' : k}
    (hμ : μ ≠ 0) (hμ' : μ' ≠ 0) :
    IsEmpty (qhV1 hm hn hp hq hpq μ lam γ hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ]
      qhV2 hm hn hp hq hpq μ' lam' hμ') :=
  isEmpty_linearEquiv_of_torsionFree_torsion (qhX k p q)
    (qhV1_x_isElemRightTorsionFree hm hn hp hq hpq hμ)
    (qhV2_x_isElemRightTorsion hm hn hp hq hpq hμ')

/-- No $\mathcal{V}_1(\mu, \lambda, \gamma)$ module is isomorphic to any
$\mathcal{V}_3(\lambda')$. -/
theorem qhV1_not_iso_qhV3 (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam γ lam' : k} (hμ : μ ≠ 0) :
    IsEmpty (qhV1 hm hn hp hq hpq μ lam γ hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ]
      qhV3 (hp.ne_zero hm.ne') (hq.ne_zero hn.ne') hpq
        (isOfFinOrder_mul_of_isPrimitiveRoot hm hn hp hq) lam') :=
  isEmpty_linearEquiv_of_torsionFree_torsion (qhX k p q)
    (qhV1_x_isElemRightTorsionFree hm hn hp hq hpq hμ)
    (qhV3_x_isElemRightTorsion (hp.ne_zero hm.ne') (hq.ne_zero hn.ne') hpq
      (isOfFinOrder_mul_of_isPrimitiveRoot hm hn hp hq) lam')

/-- No $\mathcal{V}_2(\mu, \lambda)$ module is isomorphic to any $\mathcal{V}_3(\lambda')$. -/
theorem qhV2_not_iso_qhV3 (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam lam' : k} (hμ : μ ≠ 0) :
    IsEmpty (qhV2 hm hn hp hq hpq μ lam hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ]
      qhV3 (hp.ne_zero hm.ne') (hq.ne_zero hn.ne') hpq
        (isOfFinOrder_mul_of_isPrimitiveRoot hm hn hp hq) lam') :=
  isEmpty_linearEquiv_of_torsionFree_torsion (qhY k p q)
    (qhV2_y_isElemRightTorsionFree hm hn hp hq hpq hμ)
    (qhV3_y_isElemRightTorsion (hp.ne_zero hm.ne') (hq.ne_zero hn.ne') hpq
      (isOfFinOrder_mul_of_isPrimitiveRoot hm hn hp hq) lam')

/-- Proposition 7.1: $\mathcal{V}_1(\mu,\lambda,\gamma) \cong
\mathcal{V}_1(\mu',\lambda',\gamma')$ iff $\mu^l = (\mu')^l$ and there exists
$0 \le j < l$ with $\lambda = p^j \lambda'$ and $\gamma = q^{-j} \gamma'$. -/
theorem qhV1_iso_iff (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam γ μ' lam' γ' : k}
    (hμ : μ ≠ 0) (hμ' : μ' ≠ 0) (hlam' : lam' ≠ 0) (hγ' : γ' ≠ 0) :
    Nonempty (qhV1 hm hn hp hq hpq μ lam γ hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ]
        qhV1 hm hn hp hq hpq μ' lam' γ' hμ') ↔
      μ ^ Nat.lcm m n = μ' ^ Nat.lcm m n ∧
        ∃ j : ℕ, j < Nat.lcm m n ∧ lam = p ^ j * lam' ∧ γ = (q⁻¹) ^ j * γ' := by
  have hl := Nat.lcm_pos hm hn
  constructor
  · rintro ⟨φ⟩
    obtain ⟨j, ξ, hξ, hφ0, hlamEq, hγEq⟩ := exists_eq_smul_basis_of_linearEquiv
      (qhV1.equivFun hm hn hp hq hpq μ' lam' γ' hμ') (fun i ↦ p ^ i.val * lam')
      (fun i ↦ (q⁻¹) ^ i.val * γ')
      (fun i ↦ by rw [qhV1_equivFun_symm_single, qhV1_op_qhZ])
      (fun i ↦ by rw [qhV1_equivFun_symm_single, qhV1_op_qhTheta])
      (fun _ _ hα hβ ↦
        sep_pow_pair_lcm hm hn hp hq (mul_right_cancel₀ hlam' hα) (mul_right_cancel₀ hγ' hβ))
      φ (qhV1_vec_ne_zero ⟨0, hl⟩) (a₀ := lam) (b₀ := γ)
      (by rw [qhV1_op_qhZ]; simp) (by simp)
    rw [← qhV1_equivFun_symm_single] at hφ0
    exact ⟨qhFin_pow_lcm_eq φ hl qhV1_op_qhX_pow_lcm qhV1_op_qhX_pow_lcm hξ hφ0,
      j.val, j.isLt, hlamEq, hγEq⟩
  · rintro ⟨hμl, j, _, hlamEq, hγEq⟩
    let ψ := qhFinShiftLinearEquiv hl (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
      (qhV1.equivFun hm hn hp hq hpq μ' lam' γ' hμ') j
      (fun i ↦ (μ⁻¹ * μ') ^ i.val) (fun _ ↦ pow_ne_zero _ (mul_ne_zero (inv_ne_zero hμ) hμ'))
    refine ⟨qhRightLinearEquivOfGenerators ψ ?_ ?_ ?_⟩
    · intro v; exact qhShift_cyclicNext_comm hl (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
        (qhV1.equivFun hm hn hp hq hpq μ' lam' γ' hμ') (qhX k p q) j hμ hμ' hμl
        (fun i ↦ by simp only [qhV1_equivFun_symm_single]; exact qhV1_op_qhX i)
        (fun i ↦ by simp only [qhV1_equivFun_symm_single]; exact qhV1_op_qhX i) v
    · intro v; refine qhFinShift_act_basis hl (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
        (qhV1.equivFun hm hn hp hq hpq μ' lam' γ' hμ') (qhY k p q) j _ _ (qhFinPrev hl) _ _
        (fun i ↦ by simp only [qhV1_equivFun_symm_single]; exact qhV1_op_qhY i)
        (fun i ↦ by simp only [qhV1_equivFun_symm_single]; exact qhV1_op_qhY i)
        (qhFinPerm_pow_prev hl j) (fun i ↦ ?_) v
      have hpql : (p * q) ^ Nat.lcm m n = 1 := by
        rw [mul_pow, pow_lcm_left_eq_one n hp, pow_lcm_right_eq_one m hq, mul_one]
      have hqj : (q⁻¹) ^ ((qhFinPerm hl ^ j) i).val = (q⁻¹) ^ (i.val + j) := by
        rw [qhFinPerm_pow_val]; exact inv_pow_mod_eq_of_pow_eq_one (pow_lcm_right_eq_one m hq) _
      have hpqj : (p * q) ^ ((qhFinPerm hl ^ j) i).val = (p * q) ^ (i.val + j) := by
        rw [qhFinPerm_pow_val]; exact pow_mod_eq_of_pow_eq_one hpql _
      rw [hqj, hpqj, hlamEq, hγEq, pow_add, pow_add, mul_pow p q j]
      have hmu := shift_pow_prev_ratio hl hμ hμ' hμl i
      calc (μ⁻¹ * μ') ^ (qhFinPrev hl i).val *
            (μ⁻¹ * (q⁻¹) ^ i.val * ((p * q * ((q⁻¹) ^ j * γ') -
              (p * q) ^ i.val * (p ^ j * lam')) / (p * q - 1)))
          = (μ⁻¹ * (μ⁻¹ * μ') ^ (qhFinPrev hl i).val) * ((q⁻¹) ^ i.val *
              ((p * q * ((q⁻¹) ^ j * γ') - (p * q) ^ i.val * (p ^ j * lam')) /
                (p * q - 1))) := by ring
        _ = ((μ⁻¹ * μ') ^ i.val * μ'⁻¹) * ((q⁻¹) ^ i.val *
              ((p * q * ((q⁻¹) ^ j * γ') - (p * q) ^ i.val * (p ^ j * lam')) /
                (p * q - 1))) := by rw [← hmu]
        _ = μ'⁻¹ * ((q⁻¹) ^ i.val * (q⁻¹) ^ j) *
              ((p * q * γ' - (p * q) ^ i.val * (p ^ j * q ^ j) * lam') / (p * q - 1)) *
              (μ⁻¹ * μ') ^ i.val := by
            simp only [inv_pow]
            field_simp [hq.ne_zero hn.ne', sub_ne_zero.mpr hpq]
    · intro v; refine qhFinShift_act_basis hl (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
        (qhV1.equivFun hm hn hp hq hpq μ' lam' γ' hμ') (qhZ k p q) j _ _ id _ _
        (fun i ↦ by simp only [qhV1_equivFun_symm_single, id_eq]; exact qhV1_op_qhZ i)
        (fun i ↦ by simp only [qhV1_equivFun_symm_single, id_eq]; exact qhV1_op_qhZ i)
        (fun _ ↦ rfl) (fun i ↦ ?_) v
      have hpj : p ^ ((qhFinPerm hl ^ j) i).val = p ^ (i.val + j) := by
        rw [qhFinPerm_pow_val]; exact pow_mod_eq_of_pow_eq_one (pow_lcm_left_eq_one n hp) _
      rw [hpj, pow_add, hlamEq]; simp only [id_eq]; ring

/-- Repaired Proposition 7.2: $\mathcal{V}_2(\mu,\lambda) \cong
\mathcal{V}_2(\mu',\lambda')$ iff $\mu^l = (\mu')^l$ and there exists $j < l$ with
$(pq)^j = 1$ and $\lambda = q^j \lambda'$. -/
theorem qhV2_iso_iff (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam μ' lam' : k}
    (hμ : μ ≠ 0) (hμ' : μ' ≠ 0) (hlam' : lam' ≠ 0) :
    Nonempty (qhV2 hm hn hp hq hpq μ lam hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ]
        qhV2 hm hn hp hq hpq μ' lam' hμ') ↔
      μ ^ Nat.lcm m n = μ' ^ Nat.lcm m n ∧
        ∃ j : ℕ, j < Nat.lcm m n ∧ (p * q) ^ j = 1 ∧ lam = q ^ j * lam' := by
  have hl := Nat.lcm_pos hm hn
  constructor
  · rintro ⟨φ⟩
    obtain ⟨j, ξ, hξ, hφ0, hpjEq, hqjEq⟩ := exists_eq_smul_basis_of_linearEquiv
      (qhV2.equivFun hm hn hp hq hpq μ' lam' hμ') (fun i ↦ (p⁻¹) ^ i.val * lam')
      (fun i ↦ q ^ i.val * lam')
      (fun i ↦ by rw [qhV2_equivFun_symm_single, qhV2_op_qhZ])
      (fun i ↦ by rw [qhV2_equivFun_symm_single, qhV2_op_qhTheta])
      (fun _ _ hα hβ ↦ sep_pow_pair_lcm hm hn hp hq
        (by simpa [inv_pow] using mul_right_cancel₀ hlam' hα)
        (by simpa [inv_pow] using mul_right_cancel₀ hlam' hβ))
      φ (qhV2_vec_ne_zero ⟨0, hl⟩) (a₀ := lam) (b₀ := lam)
      (by rw [qhV2_op_qhZ]; simp) (by simp)
    rw [← qhV2_equivFun_symm_single] at hφ0
    have hμl := qhFin_pow_lcm_eq φ hl qhV2_op_qhY_pow_lcm qhV2_op_qhY_pow_lcm hξ hφ0
    have hpqj : (p * q) ^ j.val = 1 := by
      have hinvq : (p⁻¹) ^ j.val = q ^ j.val := mul_right_cancel₀ hlam' (hpjEq.symm.trans hqjEq)
      calc (p * q) ^ j.val = p ^ j.val * q ^ j.val := mul_pow _ _ _
        _ = p ^ j.val * (p⁻¹) ^ j.val := by rw [← hinvq]
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (hp.ne_zero hm.ne'), one_pow]
    exact ⟨hμl, j.val, j.isLt, hpqj, hqjEq⟩
  · rintro ⟨hμl, j, _, hpqj, hlamEq⟩
    let ψ := qhFinShiftLinearEquiv hl (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
      (qhV2.equivFun hm hn hp hq hpq μ' lam' hμ') j
      (fun i ↦ (μ⁻¹ * μ') ^ i.val) (fun _ ↦ pow_ne_zero _ (mul_ne_zero (inv_ne_zero hμ) hμ'))
    refine ⟨qhRightLinearEquivOfGenerators ψ ?_ ?_ ?_⟩
    · intro v; refine qhFinShift_act_basis hl (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
        (qhV2.equivFun hm hn hp hq hpq μ' lam' hμ') (qhX k p q) j _ _ (qhFinPrev hl) _ _
        (fun i ↦ by simp only [qhV2_equivFun_symm_single]; exact qhV2_op_qhX i)
        (fun i ↦ by simp only [qhV2_equivFun_symm_single]; exact qhV2_op_qhX i)
        (qhFinPerm_pow_prev hl j) (fun i ↦ ?_) v
      have hpq_mod : pqNumber p q ((qhFinPerm hl ^ j) i).val = pqNumber p q (j + i.val) := by
        rw [qhFinPerm_pow_val, add_comm i.val j]
        exact pqNumber_mod_eq_of_pow_eq_one (hp.ne_zero hm.ne') hpq
          (pow_lcm_left_eq_one n hp) (pow_lcm_right_eq_one m hq) _
      rw [hpq_mod, pqNumber_add_of_mul_pow_eq_one (hp.ne_zero hm.ne') hpq hpqj i.val]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · rw [qhFinPrev_val_pos hl (Nat.pos_of_ne_zero hi0)]
        have hpow : (μ⁻¹ * μ') ^ (i.val - 1) * μ⁻¹ = (μ⁻¹ * μ') ^ i.val * μ'⁻¹ := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          rw [ht, Nat.succ_sub_one, pow_succ']; field_simp [hμ, hμ']
        calc (μ⁻¹ * μ') ^ (i.val - 1) * (μ⁻¹ * lam * pqNumber p q i.val)
            = ((μ⁻¹ * μ') ^ (i.val - 1) * μ⁻¹) * lam * pqNumber p q i.val := by ring
          _ = ((μ⁻¹ * μ') ^ i.val * μ'⁻¹) * (q ^ j * lam') * pqNumber p q i.val := by
              rw [hpow, hlamEq]
          _ = μ'⁻¹ * lam' * (q ^ j * pqNumber p q i.val) * (μ⁻¹ * μ') ^ i.val := by ring
    · intro v; exact qhShift_cyclicNext_comm hl (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
        (qhV2.equivFun hm hn hp hq hpq μ' lam' hμ') (qhY k p q) j hμ hμ' hμl
        (fun i ↦ by simp only [qhV2_equivFun_symm_single]; exact qhV2_op_qhY i)
        (fun i ↦ by simp only [qhV2_equivFun_symm_single]; exact qhV2_op_qhY i) v
    · intro v; refine qhFinShift_act_basis hl (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
        (qhV2.equivFun hm hn hp hq hpq μ' lam' hμ') (qhZ k p q) j _ _ id _ _
        (fun i ↦ by simp only [qhV2_equivFun_symm_single, id_eq]; exact qhV2_op_qhZ i)
        (fun i ↦ by simp only [qhV2_equivFun_symm_single, id_eq]; exact qhV2_op_qhZ i)
        (fun _ ↦ rfl) (fun i ↦ ?_) v
      have hpj : (p⁻¹) ^ ((qhFinPerm hl ^ j) i).val = (p⁻¹) ^ (i.val + j) := by
        rw [qhFinPerm_pow_val]; exact inv_pow_mod_eq_of_pow_eq_one (pow_lcm_left_eq_one n hp) _
      have hpqj' : (p⁻¹) ^ j = q ^ j := by
        apply mul_left_cancel₀ (pow_ne_zero j (hp.ne_zero hm.ne'))
        rw [← mul_pow, mul_inv_cancel₀ (hp.ne_zero hm.ne'), one_pow, ← mul_pow, hpqj]
      rw [hpj, pow_add, hpqj', hlamEq]; simp only [id_eq]; ring

/-- Conditional recovery of Proposition 7.2 when $\mathrm{ord}(pq) = \mathrm{lcm}(m, n)$. -/
theorem qhV2_iso_iff_of_orderOf_eq_lcm (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) (hord : orderOf (p * q) = Nat.lcm m n)
    {μ lam μ' lam' : k} (hμ : μ ≠ 0) (hμ' : μ' ≠ 0) (hlam' : lam' ≠ 0) :
    Nonempty (qhV2 hm hn hp hq hpq μ lam hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ]
        qhV2 hm hn hp hq hpq μ' lam' hμ') ↔
      μ ^ Nat.lcm m n = μ' ^ Nat.lcm m n ∧ lam = lam' := by
  rw [qhV2_iso_iff hm hn hp hq hpq hμ hμ' hlam']
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨0, Nat.lcm_pos hm hn, by simp, by simp [h]⟩⟩
  rintro ⟨j, hjl, hpqj, hlamEq⟩
  have hj0 : j = 0 :=
    Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one hpqj) (hord.symm ▸ hjl)
  simpa [hj0] using hlamEq

/-- Erratum #2 counterexample: over $\overline{\mathbb{F}}_5$ (`AlgebraicClosure (ZMod 5)`) with
$p = q = 2$ ($m = n = l = 4$, $pq = 4 \ne 1$, $\mathrm{ord}(pq) = 2 < 4$),
$\mathcal{V}_2(1, -1) \cong \mathcal{V}_2(1, 1)$ despite $-1 \neq 1$. -/
theorem erratum_v2_iso_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let k := AlgebraicClosure (ZMod 5)
    let p : k := algebraMap (ZMod 5) k 2
    ∃ (hp : IsPrimitiveRoot p 4) (hpq : p * p ≠ 1) (h1 : (1 : k) ≠ 0),
      IsAlgClosed k ∧ (-1 : k) ≠ 0 ∧ (-1 : k) ≠ 1 ∧ orderOf (p * p) < Nat.lcm 4 4 ∧
      Nonempty (qhV2 (by decide) (by decide) hp hp hpq (1 : k) (-1) h1 ≃ₗ[
          (QuantumHeisenberg k p p)ᵐᵒᵖ]
        qhV2 (by decide) (by decide) hp hp hpq (1 : k) 1 h1) := by
  intro _ k p
  have hp5 : IsPrimitiveRoot (2 : ZMod 5) 4 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun t ht ↦ Nat.dvd_of_mod_eq_zero ?_⟩
    have hmod : (2 : ZMod 5) ^ (t % 4) = 1 := by
      simpa [pow_mod_eq_of_pow_eq_one (show (2 : ZMod 5) ^ 4 = 1 by decide)] using ht
    have hlt : t % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hr : t % 4 <;> first | rfl | exact absurd hmod (by decide)
  have hinj : Function.Injective (algebraMap (ZMod 5) k) := RingHom.injective _
  have hp : IsPrimitiveRoot p 4 := hp5.map_of_injective hinj
  have hpq : p * p ≠ 1 := by
    rw [← map_mul, ← map_one (algebraMap (ZMod 5) k)]
    exact hinj.ne (by decide)
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  have hm1_0 : (-1 : k) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hm1_1 : (-1 : k) ≠ 1 := by
    rw [← map_one (algebraMap (ZMod 5) k), ← map_neg]
    exact hinj.ne (by decide)
  have hsq : (p * p) ^ 2 = 1 := by
    rw [← map_mul, ← map_pow, show ((2 : ZMod 5) * 2) ^ 2 = 1 by decide, map_one]
  have hord : orderOf (p * p) < Nat.lcm 4 4 :=
    lt_of_le_of_lt (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq)) (by decide)
  refine ⟨hp, hpq, h1, inferInstance, hm1_0, hm1_1, hord, ?_⟩
  rw [qhV2_iso_iff (by decide) (by decide) hp hp hpq h1 h1 h1]
  refine ⟨rfl, 2, by decide, hsq, ?_⟩
  rw [mul_one, ← map_pow, ← map_one (algebraMap (ZMod 5) k), ← map_neg,
    show (2 : ZMod 5) ^ 2 = -1 by decide]

/-- Proposition 7.3: $\mathcal{V}_3(\lambda) \cong \mathcal{V}_3(\lambda')$ iff
$\lambda = \lambda'$. -/
theorem qhV3_iso_iff (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1)
    (hfin : IsOfFinOrder (p * q)) {lam lam' : k} (hlam' : lam' ≠ 0) :
    Nonempty (qhV3 hp₀ hq₀ hpq hfin lam ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ]
        qhV3 hp₀ hq₀ hpq hfin lam') ↔
      lam = lam' := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨j, _, _, _, hpjEq, hqjEq⟩ := exists_eq_smul_basis_of_linearEquiv
      (qhV3.equivFun hp₀ hq₀ hpq hfin lam') (fun i ↦ (p⁻¹) ^ i.val * lam')
      (fun i ↦ q ^ i.val * lam')
      (fun i ↦ by rw [qhV3_equivFun_symm_single, qhV3_op_qhZ])
      (fun i ↦ by rw [qhV3_equivFun_symm_single, qhV3_op_qhTheta])
      (fun _ _ hα hβ ↦ sep_pow_pair_orderOf hp₀ hq₀
        (mul_right_cancel₀ hlam' hα) (mul_right_cancel₀ hlam' hβ))
      φ (qhV3_vec_ne_zero ⟨0, hfin.orderOf_pos⟩) (a₀ := lam) (b₀ := lam)
      (by rw [qhV3_op_qhZ]; simp) (by simp)
    have hinvq : (p⁻¹) ^ j.val = q ^ j.val := mul_right_cancel₀ hlam' (hpjEq.symm.trans hqjEq)
    have hpqj : (p * q) ^ j.val = 1 := by
      calc (p * q) ^ j.val = p ^ j.val * q ^ j.val := mul_pow _ _ _
        _ = p ^ j.val * (p⁻¹) ^ j.val := by rw [← hinvq]
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp₀, one_pow]
    have hj0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one hpqj) j.isLt
    simpa [hj0] using hpjEq
  · rintro rfl; exact ⟨LinearEquiv.refl _ _⟩

end Isomorphisms

end Papers.arxiv_2402_03793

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

public import PaperLib.Algebra.PolynomialIdentity.MinimalDegree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2402_03793.Defs
public import Papers.arxiv_2402_03793.SimpleModuleV3
public import Papers.arxiv_2402_03793.SimpleModules

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2402_03793.MaxOrder
import Papers.arxiv_2402_03793.PIDegree
import Papers.arxiv_2402_03793.QuotientsAndPI
import Papers.arxiv_2402_03793.SimpleModuleHelpers

/-!
# Classification of Simple Modules over $\mathcal{H}_{p,q}$ at Roots of Unity

This module formalizes Subsection 6.3 and the main classification theorems of Section 6 of Bera,
Mandal, and Nandy (*Quantum Heisenberg Enveloping Algebras at roots of unity*,
`arXiv:2402.03793v1`) in Lean with standard axioms:
- Explicit isomorphism classification of simple $z, \theta$-torsionfree right
  $\mathcal{H}_{p,q}$-modules into $\mathcal{V}_1(\mu, \lambda, \gamma)$,
  $\mathcal{V}_2(\mu, \lambda)$, and $\mathcal{V}_3(\lambda)$ (**Theorem 6.1**).
- Complete trichotomy for all simple right $\mathcal{H}_{p,q}$-modules over an algebraically
  closed field (`qh_simpleModule_complete_classification`).
- Dimension-maximality equivalence $\dim_k(\mathcal{N}) = \mathrm{PI\text{-}deg}(\mathcal{H}_{p,q})
  \iff \mathcal{N}$ is $z, \theta$-torsionfree when $m \nmid n$, $n \nmid m$, and
  $\mathrm{ord}(pq) = \mathrm{lcm}(m, n)$ (**Theorem 6.2**).
- Non-omissibility of the non-divisibility hypothesis when $m \mid n$ or $n \mid m$
  (**Corollary 6.1**).

## Main declarations

- `qh_zTorsionFree_thetaTorsionFree_classification` (**Theorem 6.1**),
  `qh_zTorsionFree_thetaTorsionFree_exhaustive`, `qh_simpleModule_complete_classification`.
- `qh_finrank_eq_piDegree_iff_z_theta_torsionFree` (**Theorem 6.2**),
  `qh_exists_nondividing_maxOrder_characterization`.
- `qh_exists_zTorsion_maximal_of_dvd`, `qh_exists_thetaTorsion_maximal_of_dvd` (**Corollary 6.1**).

## Source correspondence

- Subsection 6.3 (Cases I–III, lines 392–406) and Theorem 6.1 (`\label{classi}`, lines 408–415).
- Theorem 6.2 (`\label{nesu}`, lines 417–424) and Corollary 6.1 (lines 426–431).
-/

public noncomputable section

namespace Papers.arxiv_2402_03793

open MulOpposite (op op_add op_mul op_one op_smul op_sub op_surjective)

/-! ### 1. Eigenvalue, Schur, and cyclic-submodule helpers -/

section ClassificationHelpers

variable {k : Type*} [Field k] {p q : k} {V : Type*} [AddCommGroup V] [Module k V]
  [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]

private def qhRightActEnd (a : QuantumHeisenberg k p q) : Module.End k V where
  toFun m := op a • m
  map_add' := smul_add _
  map_smul' c m := qh_op_smul_smul c a m

private lemma qh_center_act_scalar [IsAlgClosed k] [FiniteDimensional k V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    {a : QuantumHeisenberg k p q} (ha : a ∈ Subalgebra.center k (QuantumHeisenberg k p q)) :
    ∃ α : k, ∀ v : V, op a • v = α • v := by
  have _ := IsSimpleModule.nontrivial (QuantumHeisenberg k p q)ᵐᵒᵖ V
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue (qhRightActEnd (V := V) a)
  obtain ⟨w, hw⟩ := hα.exists_hasEigenvector
  let K : Submodule (QuantumHeisenberg k p q)ᵐᵒᵖ V :=
    { carrier := { v : V | op a • v = α • v }
      zero_mem' := by simp
      add_mem' := fun {v₁ v₂} h₁ h₂ ↦ by change _ = _; rw [smul_add, h₁, h₂, smul_add]
      smul_mem' := fun u v hv ↦ by
        obtain ⟨u₀, rfl⟩ := op_surjective u
        change op a • op u₀ • v = α • op u₀ • v
        rw [← mul_smul, ← op_mul, Subalgebra.mem_center_iff.mp ha u₀, op_mul, mul_smul, hv,
          qh_op_smul_smul] }
  have hK : K ≠ ⊥ := fun hb ↦ hw.2 (by
    have hm : w ∈ K := hw.apply_eq_smul
    rw [hb] at hm; exact hm)
  exact ⟨α, fun v ↦ ((eq_bot_or_eq_top K).resolve_left hK ▸ Submodule.mem_top : v ∈ K)⟩

private lemma qh_common_eigenvector [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (f g : Module.End k V) (hcomm : f ∘ₗ g = g ∘ₗ f) :
    ∃ v : V, v ≠ 0 ∧ ∃ α β : k, f v = α • v ∧ g v = β • v := by
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue f
  obtain ⟨w, hw⟩ := hα.exists_hasEigenvector
  have _ : Nontrivial (f.eigenspace α) := Submodule.nontrivial_iff_ne_bot.mpr fun hb ↦
    hw.2 (by rw [← Submodule.mem_bot (R := k), ← hb]; exact hw.1)
  let gE : Module.End k (f.eigenspace α) := g.restrict fun v hv ↦
    Module.End.mem_eigenspace_iff.mpr <| by
      change (f ∘ₗ g) v = α • g v
      rw [hcomm, LinearMap.comp_apply, Module.End.mem_eigenspace_iff.mp hv, map_smul]
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue gE
  obtain ⟨v, hv⟩ := hβ.exists_hasEigenvector
  exact ⟨v.1, fun h0 ↦ hv.2 (Subtype.ext h0), α, β,
    Module.End.mem_eigenspace_iff.mp v.2, congrArg Subtype.val hv.apply_eq_smul⟩

private lemma qh_ker_qhX_eigenvector [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    {l : ℕ} (hkill : ∀ v : V, op (qhX k p q ^ l) • v = 0)
    (hztf : IsElemRightTorsionFree (qhZ k p q) V) :
    ∃ w : V, w ≠ 0 ∧ op (qhX k p q) • w = 0 ∧
      ∃ lam : k, lam ≠ 0 ∧ op (qhZ k p q) • w = lam • w := by
  let Xm := qhRightActEnd (V := V) (qhX k p q)
  let K := LinearMap.ker Xm
  have hK : K ≠ ⊥ := fun hb ↦ by
    have hinj (w : V) (hw : Xm w = 0) : w = 0 := by
      have hm : w ∈ K := hw; rwa [hb] at hm
    have hpow : ∀ t (w : V), op (qhX k p q ^ t) • w = 0 → w = 0 := fun t ↦ Nat.rec (by simp)
      (fun _ ih w hw ↦ ih w (hinj _ (by rwa [pow_succ, op_mul, mul_smul] at hw))) t
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V); exact hv₀ (hpow l v₀ (hkill v₀))
  have _ : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  let ZK : Module.End k K := (qhRightActEnd (V := V) (qhZ k p q)).restrict fun w hw ↦
    LinearMap.mem_ker.mpr <| by
      change op (qhX k p q) • op (qhZ k p q) • w = 0
      rw [← mul_smul, ← op_mul, qhZ_mul_qhX, op_smul, IsScalarTower.smul_assoc,
        op_mul, mul_smul, show op (qhX k p q) • w = 0 from hw, smul_zero, smul_zero]
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue ZK
  obtain ⟨w, hw⟩ := hlam.exists_hasEigenvector
  have hwz : op (qhZ k p q) • w.1 = lam • w.1 := congrArg Subtype.val hw.apply_eq_smul
  exact ⟨w.1, fun h0 ↦ hw.2 (Subtype.ext h0), w.2, lam, fun h0 ↦ hw.2 <| Subtype.ext <|
    isElemRightTorsionFree_iff.mp hztf w.1 ⟨1, by rw [pow_one, hwz, h0, zero_smul]⟩, hwz⟩

private lemma qh_simple_equiv_of_nonzero_hom {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V₁]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V₁]
    [AddCommGroup V₂] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V₂]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V₂]
    (φ : V₁ →ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V₂) {v₀ : V₁} (hv₀ : φ v₀ ≠ 0) :
    Nonempty (V₁ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V₂) := by
  have hker : LinearMap.ker φ = ⊥ := (eq_bot_or_eq_top (LinearMap.ker φ)).resolve_right fun h ↦
    hv₀ (LinearMap.mem_ker.mp (by rw [h]; trivial))
  have hran : LinearMap.range φ = ⊤ := (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun h ↦
    hv₀ (by
      have hm : φ v₀ ∈ LinearMap.range φ := ⟨v₀, rfl⟩
      rwa [h, Submodule.mem_bot] at hm)
  exact ⟨LinearEquiv.ofBijective φ
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩⟩

private lemma qh_center_pow_dichotomy [IsAlgClosed k] [FiniteDimensional k V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    {a : QuantumHeisenberg k p q} {l : ℕ} (hl : 0 < l)
    (ha : a ^ l ∈ Subalgebra.center k (QuantumHeisenberg k p q)) :
    (IsElemRightTorsionFree a V ∧ ∃ α : k, α ≠ 0 ∧ ∀ v : V, op (a ^ l) • v = α • v) ∨
      (IsElemRightTorsion a V ∧ ∀ v : V, op (a ^ l) • v = 0) := by
  have _ := IsSimpleModule.nontrivial (QuantumHeisenberg k p q)ᵐᵒᵖ V
  obtain ⟨α, hα⟩ := qh_center_act_scalar (V := V) ha
  by_cases hα0 : α = 0
  · have hkill : ∀ v : V, op (a ^ l) • v = 0 := fun v ↦ by rw [hα v, hα0, zero_smul]
    exact Or.inr ⟨isElemRightTorsion_iff.mpr fun v ↦ ⟨l, hkill v⟩, hkill⟩
  · refine Or.inl ⟨isElemRightTorsionFree_of_injective fun u v huv ↦ smul_right_injective V hα0 ?_,
        α, hα0, hα⟩
    have ho (w : V) : op (a ^ (l - 1)) • op a • w = α • w := by
      rw [← mul_smul, ← op_mul, ← pow_succ', Nat.sub_add_cancel hl, hα w]
    change op a • u = op a • v at huv
    dsimp only; rw [← ho u, huv, ho v]

private lemma qh_not_both_torsion_torsionFree {A : Type*} [Ring A] (a : A) {M : Type*}
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Nontrivial M] :
    ¬ (IsElemRightTorsion a M ∧ IsElemRightTorsionFree a M) := by
  rintro ⟨ht, htf⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (isElemRightTorsionFree_iff.mp htf m (isElemRightTorsion_iff.mp ht m))

private lemma qh_simple_finiteDimensional [IsAlgClosed k] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1)
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V] : FiniteDimensional k V :=
  (qh_isSimpleModule_finrank_le_piDegree (hp.ne_zero hm.ne') (hq.ne_zero hn.ne') hpq
    (hp.isOfFinOrder hm.ne') (hq.isOfFinOrder hn.ne')).1

private lemma qhX_dichotomy [IsAlgClosed k] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1)
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V] :
    (IsElemRightTorsionFree (qhX k p q) V ∧
      ∃ α : k, α ≠ 0 ∧ ∀ v : V, op (qhX k p q ^ Nat.lcm m n) • v = α • v) ∨
      (IsElemRightTorsion (qhX k p q) V ∧ ∀ v : V, op (qhX k p q ^ Nat.lcm m n) • v = 0) :=
  let _ := qh_simple_finiteDimensional (V := V) hm hn hp hq hpq
  qh_center_pow_dichotomy (Nat.lcm_pos hm hn) (qhX_pow_mem_center (hp.ne_zero hm.ne') hpq
    (pow_lcm_left_eq_one n hp) (pow_lcm_right_eq_one m hq))

private lemma qhY_dichotomy [IsAlgClosed k] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1)
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V] :
    (IsElemRightTorsionFree (qhY k p q) V ∧
      ∃ β : k, β ≠ 0 ∧ ∀ v : V, op (qhY k p q ^ Nat.lcm m n) • v = β • v) ∨
      (IsElemRightTorsion (qhY k p q) V ∧ ∀ v : V, op (qhY k p q ^ Nat.lcm m n) • v = 0) :=
  let _ := qh_simple_finiteDimensional (V := V) hm hn hp hq hpq
  qh_center_pow_dichotomy (Nat.lcm_pos hm hn) (qhY_pow_mem_center (hp.ne_zero hm.ne') hpq
    (pow_lcm_left_eq_one n hp) (pow_lcm_right_eq_one m hq))

private lemma qh_map_op_of_basis {U ι : Type*} [AddCommGroup U] [Module k U]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ U] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ U]
    (b : Module.Basis ι k U) (f₀ : U →ₗ[k] V) (a : QuantumHeisenberg k p q)
    (hb : ∀ i : ι, f₀ (op a • b i) = op a • f₀ (b i)) (u : U) :
    f₀ (op a • u) = op a • f₀ u :=
  LinearMap.congr_fun (b.ext fun i ↦ by
    change (f₀ ∘ₗ qhRightActEnd (V := U) a) (b i) = (qhRightActEnd (V := V) a ∘ₗ f₀) (b i)
    exact hb i) u

private lemma qhZ_smul_qhY_pow (hp₀ : p ≠ 0) {w : V} {lam : k}
    (hwz : op (qhZ k p q) • w = lam • w) (j : ℕ) :
    op (qhZ k p q) • op (qhY k p q ^ j) • w =
      ((p⁻¹) ^ j * lam) • (op (qhY k p q ^ j) • w) := by
  rw [← mul_smul, ← op_mul, show qhY k p q ^ j * qhZ k p q =
    (p⁻¹) ^ j • (qhZ k p q * qhY k p q ^ j) by
    rw [qh_smul_pow_comm qhZ_mul_qhY j, smul_smul, ← mul_pow, inv_mul_cancel₀ hp₀,
      one_pow, one_smul],
    op_smul, IsScalarTower.smul_assoc, op_mul, mul_smul, hwz, qh_op_smul_smul, smul_smul]

private lemma qh_finrank_eq_of_op_linearEquiv {U : Type*} [AddCommGroup U] [Module k U]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ U] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ U]
    (e : U ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V) :
    Module.finrank k U = Module.finrank k V :=
  LinearEquiv.finrank_eq
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := e.map_add, map_smul' := fun c u ↦ by
        rw [← algebraMap_smul (QuantumHeisenberg k p q)ᵐᵒᵖ, e.map_smul, algebraMap_smul]; rfl }

end ClassificationHelpers

/-! ### 2. Cases I–III and Theorem 6.1 -/

section CaseAnalysis

variable {k : Type*} [Field k] [IsAlgClosed k] {p q : k} {m n : ℕ}

/-- **Subsection 6.3 (Case I)**: a simple $z, \theta$-torsionfree, $x$-torsionfree right
$\mathcal{H}_{p,q}$-module is isomorphic to $\mathcal{V}_1(\mu, \lambda, \gamma)$ for some
$\mu, \lambda, \gamma \in k^*$. -/
theorem qh_z_theta_torsionFree_iso_v1 (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {V : Type*} [AddCommGroup V] [Module k V]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    (hz : IsElemRightTorsionFree (qhZ k p q) V)
    (htheta : IsElemRightTorsionFree (qhTheta k p q) V)
    (hx : IsElemRightTorsionFree (qhX k p q) V) :
    ∃ (μ lam γ : k) (hμ : μ ≠ 0), lam ≠ 0 ∧ γ ≠ 0 ∧
      Nonempty (qhV1 hm hn hp hq hpq μ lam γ hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V) := by
  have hp₀ := hp.ne_zero hm.ne'; have hq₀ := hq.ne_zero hn.ne'
  have hl := Nat.lcm_pos hm hn; have hpl := pow_lcm_left_eq_one n hp
  have hql := pow_lcm_right_eq_one m hq
  have _ := qh_simple_finiteDimensional (V := V) hm hn hp hq hpq
  have _ := IsSimpleModule.nontrivial (QuantumHeisenberg k p q)ᵐᵒᵖ V
  rcases qhX_dichotomy (V := V) hm hn hp hq hpq with ⟨_, α, hα0, hα⟩ | ⟨hxt, _⟩
  · have hcomm : qhRightActEnd (V := V) (qhZ k p q) ∘ₗ qhRightActEnd (V := V) (qhTheta k p q) =
        qhRightActEnd (V := V) (qhTheta k p q) ∘ₗ qhRightActEnd (V := V) (qhZ k p q) := by
      ext v
      change op (qhZ k p q) • op (qhTheta k p q) • v = op (qhTheta k p q) • op (qhZ k p q) • v
      rw [← mul_smul, ← op_mul, ← mul_smul, ← op_mul, qhTheta_mul_qhZ hp₀]
    obtain ⟨v, hv0, lam, γ, hvz, hvt⟩ := qh_common_eigenvector _ _ hcomm
    change op (qhZ k p q) • v = lam • v at hvz
    change op (qhTheta k p q) • v = γ • v at hvt
    have hlam0 : lam ≠ 0 := fun h0 ↦
      hv0 (isElemRightTorsionFree_iff.mp hz v ⟨1, by rw [pow_one, hvz, h0, zero_smul]⟩)
    have hγ0 : γ ≠ 0 := fun h0 ↦
      hv0 (isElemRightTorsionFree_iff.mp htheta v ⟨1, by rw [pow_one, hvt, h0, zero_smul]⟩)
    obtain ⟨μ, hμl⟩ := IsAlgClosed.exists_pow_nat_eq α hl
    have hμ0 : μ ≠ 0 := fun h0 ↦ hα0 (by rw [← hμl, h0, zero_pow hl.ne'])
    let b := qhV1.basis hm hn hp hq hpq μ lam γ hμ0
    let f₀ : qhV1 hm hn hp hq hpq μ lam γ hμ0 →ₗ[k] V :=
      b.constr k fun i ↦ (μ⁻¹) ^ i.val • (op (qhX k p q ^ i.val) • v)
    have hf₀ (i : Fin (Nat.lcm m n)) :
        f₀ (qhV1.vec hm hn hp hq hpq μ lam γ hμ0 i) =
          (μ⁻¹) ^ i.val • (op (qhX k p q ^ i.val) • v) := by
      rw [← qhV1_basis_apply, Module.Basis.constr_basis]
    have hgen (a : QuantumHeisenberg k p q)
        (hb : ∀ i : Fin (Nat.lcm m n),
          f₀ (op a • qhV1.vec hm hn hp hq hpq μ lam γ hμ0 i) =
            op a • f₀ (qhV1.vec hm hn hp hq hpq μ lam γ hμ0 i)) :
        ∀ u, f₀ (op a • u) = op a • f₀ u :=
      qh_map_op_of_basis b f₀ a fun i ↦ by dsimp only [b]; rw [qhV1_basis_apply]; exact hb i
    have hxz (j : ℕ) : op (qhZ k p q) • op (qhX k p q ^ j) • v =
        (p ^ j * lam) • (op (qhX k p q ^ j) • v) := by
      rw [← mul_smul (op (qhZ k p q)), ← op_mul,
        show qhX k p q ^ j * qhZ k p q = p ^ j • (qhZ k p q * qhX k p q ^ j) by
          rw [qh_smul_pow_comm qhZ_mul_qhX j, smul_smul, ← mul_pow, mul_inv_cancel₀ hp₀,
            one_pow, one_smul],
        op_smul, IsScalarTower.smul_assoc, op_mul, mul_smul, hvz, qh_op_smul_smul, smul_smul]
    have hxt_pow (j : ℕ) : op (qhTheta k p q) • op (qhX k p q ^ j) • v =
        ((q⁻¹) ^ j * γ) • (op (qhX k p q ^ j) • v) := by
      rw [← mul_smul (op (qhTheta k p q)), ← op_mul,
        show qhX k p q ^ j * qhTheta k p q = (q⁻¹) ^ j • (qhTheta k p q * qhX k p q ^ j) by
          rw [qh_smul_pow_comm qhTheta_mul_qhX j, smul_smul, ← mul_pow, inv_mul_cancel₀ hq₀,
            one_pow, one_smul],
        op_smul, IsScalarTower.smul_assoc, op_mul, mul_smul, hvt, qh_op_smul_smul, smul_smul]
    have hxy_pow (j : ℕ) : op (qhY k p q) • op (qhX k p q ^ (j + 1)) • v =
        ((q - p⁻¹)⁻¹ * ((q⁻¹) ^ j * γ - p ^ j * lam)) • (op (qhX k p q ^ j) • v) := by
      have hqpi : q - p⁻¹ ≠ 0 := fun h0 ↦ hpq (by rw [sub_eq_zero.mp h0, mul_inv_cancel₀ hp₀])
      have hxy_u (u : V) (hzu : op (qhZ k p q) • u = (p ^ j * lam) • u)
          (htu : op (qhTheta k p q) • u = ((q⁻¹) ^ j * γ) • u) :
          op (qhX k p q * qhY k p q) • u =
            ((q - p⁻¹)⁻¹ * ((q⁻¹) ^ j * γ - p ^ j * lam)) • u := by
        have hrel : qhX k p q * qhY k p q = (q - p⁻¹)⁻¹ • (qhTheta k p q - qhZ k p q) := by
          rw [qhTheta_eq_xy_add_z, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hqpi, one_smul]
        rw [hrel, op_smul, IsScalarTower.smul_assoc, op_sub, sub_smul, htu, hzu, ← sub_smul,
          smul_smul]
      rw [pow_succ, ← mul_smul (op _), ← op_mul, mul_assoc (qhX k p q ^ j), op_mul, mul_smul]
      exact hxy_u _ (hxz j) (hxt_pow j)
    let φ : qhV1 hm hn hp hq hpq μ lam γ hμ0 →ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V :=
      qhRightLinearMapOfGenerators f₀
        (hgen (qhX k p q) fun i ↦ by
          rw [qhV1_op_qhX, map_smul, hf₀, hf₀, qh_op_smul_smul, smul_smul,
            ← mul_smul (op (qhX k p q)), ← op_mul, ← pow_succ]
          by_cases hi : i.val + 1 < Nat.lcm m n
          · rw [qhFinNext_val_lt hl hi, pow_succ']
            congr 1; field_simp [hμ0]
          · have him : i.val + 1 = Nat.lcm m n := by have := i.isLt; omega
            rw [qhFinNext_eq_zero hl him, him, hα, ← hμl]
            simp only [pow_zero, mul_one, op_one, one_smul, smul_smul]; congr 1
            rw [congrArg (μ ^ ·) him.symm, pow_succ', mul_left_comm, ← mul_pow,
              inv_mul_cancel₀ hμ0, one_pow, mul_one])
        (hgen (qhY k p q) fun i ↦ by
          rw [qhV1_op_qhY, map_smul, hf₀, hf₀, qh_op_smul_smul]
          set j := qhFinPrev hl i
          have hqpi : q - p⁻¹ ≠ 0 := fun h0 ↦ hpq (by rw [sub_eq_zero.mp h0, mul_inv_cancel₀ hp₀])
          rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
          · have hjl : j.val + 1 = Nat.lcm m n := by
              have hpv := qhFinPrev_val_zero hl hi0
              dsimp only [j]; rw [hpv]; omega
            have hv_eq : op (qhX k p q ^ 0) • v =
                (μ⁻¹) ^ Nat.lcm m n • (op (qhX k p q ^ (j.val + 1)) • v) := by
              rw [hjl, hα, ← hμl, smul_smul, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_smul,
                pow_zero, op_one, one_smul]
            rw [hi0, hv_eq, qh_op_smul_smul, hxy_pow j.val, smul_smul, smul_smul, smul_smul]
            congr 1
            have hpl' : p ^ (j.val + 1) = 1 := hjl.symm ▸ hpl
            have hql' : (q⁻¹) ^ (j.val + 1) = 1 := by
              rw [hjl, inv_pow, hql, inv_one]
            rw [pow_succ'] at hpl' hql'
            have hpj : p ^ j.val = p⁻¹ := mul_left_cancel₀ hp₀ (by rw [hpl', mul_inv_cancel₀ hp₀])
            have hqj : (q⁻¹) ^ j.val = q :=
              mul_left_cancel₀ (inv_ne_zero hq₀) (by rw [hql', inv_mul_cancel₀ hq₀])
            have hmul : (μ⁻¹) ^ (Nat.lcm m n) = (μ⁻¹) ^ j.val * μ⁻¹ := by
              conv_lhs => rw [← hjl, pow_succ]
            rw [hpj, hqj, hmul]
            have hsub : q - p⁻¹ = p⁻¹ * (p * q - 1) := by field_simp [hp₀]
            rw [hsub]; field_simp [hμ0, hp₀, hq₀, hqpi, sub_ne_zero.mpr hpq]
          · have hji : j.val + 1 = i.val := by
              have hpv := qhFinPrev_val_pos hl hipos
              dsimp only [j]; rw [hpv]; omega
            rw [← hji, hxy_pow j.val, smul_smul, smul_smul]
            congr 1
            have hmul : (μ⁻¹) ^ (j.val + 1) = (μ⁻¹) ^ j.val * μ⁻¹ := by rw [pow_succ]
            have hsub : q - p⁻¹ = p⁻¹ * (p * q - 1) := by field_simp [hp₀]
            rw [hmul, pow_succ', pow_succ', inv_pow, mul_pow, hsub]
            field_simp [hμ0, hp₀, hq₀, hqpi, sub_ne_zero.mpr hpq])
        (hgen (qhZ k p q) fun i ↦ by
          rw [qhV1_op_qhZ, map_smul, hf₀, qh_op_smul_smul, hxz i.val, smul_smul, smul_smul]
          congr 1; ring)
    have _ := qhV1_isSimpleModule hm hn hp hq hpq hμ0 hlam0 hγ0
    have hφ0 : φ (qhV1.vec hm hn hp hq hpq μ lam γ hμ0 ⟨0, hl⟩) ≠ 0 := by
      rw [qhRightLinearMapOfGenerators_apply, hf₀]; simpa using hv0
    exact ⟨μ, lam, γ, hμ0, hlam0, hγ0, qh_simple_equiv_of_nonzero_hom φ hφ0⟩
  · exact absurd ⟨hxt, hx⟩ (qh_not_both_torsion_torsionFree (qhX k p q))

/-- **Subsection 6.3 (Case II)**: a simple $z$-torsionfree, $x$-torsion, $y$-torsionfree right
$\mathcal{H}_{p,q}$-module is isomorphic to $\mathcal{V}_2(\mu, \lambda)$ for some
$\mu, \lambda \in k^*$. -/
theorem qh_z_theta_torsionFree_iso_v2 (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {V : Type*} [AddCommGroup V] [Module k V]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    (hz : IsElemRightTorsionFree (qhZ k p q) V)
    (hx : IsElemRightTorsion (qhX k p q) V)
    (hy : IsElemRightTorsionFree (qhY k p q) V) :
    ∃ (μ lam : k) (hμ : μ ≠ 0), lam ≠ 0 ∧
      Nonempty (qhV2 hm hn hp hq hpq μ lam hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V) := by
  have hp₀ := hp.ne_zero hm.ne'; have hl := Nat.lcm_pos hm hn
  have _ := qh_simple_finiteDimensional (V := V) hm hn hp hq hpq
  have _ := IsSimpleModule.nontrivial (QuantumHeisenberg k p q)ᵐᵒᵖ V
  rcases qhX_dichotomy (V := V) hm hn hp hq hpq with ⟨hxtf, _⟩ | ⟨_, hxkill⟩
  · exact absurd ⟨hx, hxtf⟩ (qh_not_both_torsion_torsionFree (qhX k p q))
  rcases qhY_dichotomy (V := V) hm hn hp hq hpq with ⟨_, β, hβ0, hβ⟩ | ⟨hyt, _⟩
  · obtain ⟨w, hw0, hwx, lam, hlam0, hwz⟩ := qh_ker_qhX_eigenvector hxkill hz
    obtain ⟨μ, hμl⟩ := IsAlgClosed.exists_pow_nat_eq β hl
    have hμ0 : μ ≠ 0 := fun h0 ↦ hβ0 (by rw [← hμl, h0, zero_pow hl.ne'])
    let b := qhV2.basis hm hn hp hq hpq μ lam hμ0
    let f₀ : qhV2 hm hn hp hq hpq μ lam hμ0 →ₗ[k] V :=
      b.constr k fun i ↦ (μ⁻¹) ^ i.val • (op (qhY k p q ^ i.val) • w)
    have hf₀ (i : Fin (Nat.lcm m n)) :
        f₀ (qhV2.vec hm hn hp hq hpq μ lam hμ0 i) =
          (μ⁻¹) ^ i.val • (op (qhY k p q ^ i.val) • w) := by
      rw [← qhV2_basis_apply, Module.Basis.constr_basis]
    have hgen (a : QuantumHeisenberg k p q)
        (hb : ∀ i : Fin (Nat.lcm m n),
          f₀ (op a • qhV2.vec hm hn hp hq hpq μ lam hμ0 i) =
            op a • f₀ (qhV2.vec hm hn hp hq hpq μ lam hμ0 i)) :
        ∀ u, f₀ (op a • u) = op a • f₀ u :=
      qh_map_op_of_basis b f₀ a fun i ↦ by dsimp only [b]; rw [qhV2_basis_apply]; exact hb i
    have hyz (j : ℕ) : op (qhZ k p q) • op (qhY k p q ^ j) • w =
        ((p⁻¹) ^ j * lam) • (op (qhY k p q ^ j) • w) := qhZ_smul_qhY_pow hp₀ hwz j
    let φ : qhV2 hm hn hp hq hpq μ lam hμ0 →ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V :=
      qhRightLinearMapOfGenerators f₀
        (hgen (qhX k p q) fun i ↦ by
          rw [qhV2_op_qhX, map_smul, hf₀, hf₀, qh_op_smul_smul]
          rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
          · have hzero : i = ⟨0, hl⟩ := Fin.ext hi0
            rw [hzero]; simp [hwx]
          · rw [← mul_smul (op (qhX k p q)), ← op_mul, qhY_pow_mul_qhX hp₀ i.val, op_add,
              add_smul, op_smul, IsScalarTower.smul_assoc, op_mul,
              mul_smul (op (qhY k p q ^ i.val)) (op (qhX k p q)), hwx, smul_zero,
              smul_zero, zero_add, op_smul, IsScalarTower.smul_assoc, op_mul,
              mul_smul (op (qhY k p q ^ (i.val - 1))) (op (qhZ k p q)), hwz,
              qh_op_smul_smul, smul_smul, smul_smul, smul_smul, qhFinPrev_val_pos hl hipos]
            congr 1
            have hpow : (μ⁻¹) ^ i.val = μ⁻¹ * (μ⁻¹) ^ (i.val - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hipos, pow_succ']
            rw [hpow]; ring)
        (hgen (qhY k p q) fun i ↦ by
          rw [qhV2_op_qhY, map_smul, hf₀, hf₀, qh_op_smul_smul, smul_smul,
            ← mul_smul (op (qhY k p q)), ← op_mul, ← pow_succ]
          by_cases hi : i.val + 1 < Nat.lcm m n
          · rw [qhFinNext_val_lt hl hi, pow_succ']
            congr 1; field_simp [hμ0]
          · have him : i.val + 1 = Nat.lcm m n := by have := i.isLt; omega
            rw [qhFinNext_eq_zero hl him, him, hβ, ← hμl]
            simp only [pow_zero, mul_one, op_one, one_smul, smul_smul]; congr 1
            rw [congrArg (μ ^ ·) him.symm, pow_succ', mul_left_comm, ← mul_pow,
              inv_mul_cancel₀ hμ0, one_pow, mul_one])
        (hgen (qhZ k p q) fun i ↦ by
          rw [qhV2_op_qhZ, map_smul, hf₀, qh_op_smul_smul, hyz i.val, smul_smul, smul_smul]
          congr 1; ring)
    have _ := qhV2_isSimpleModule hm hn hp hq hpq hμ0 hlam0
    have hφ0 : φ (qhV2.vec hm hn hp hq hpq μ lam hμ0 ⟨0, hl⟩) ≠ 0 := by
      rw [qhRightLinearMapOfGenerators_apply, hf₀]; simpa using hw0
    exact ⟨μ, lam, hμ0, hlam0, qh_simple_equiv_of_nonzero_hom φ hφ0⟩
  · exact absurd ⟨hyt, hy⟩ (qh_not_both_torsion_torsionFree (qhY k p q))

/-- **Subsection 6.3 (Case III)**: a simple $z$-torsionfree, $x, y$-torsion right
$\mathcal{H}_{p,q}$-module is isomorphic to $\mathcal{V}_3(\lambda)$ for some $\lambda \in k^*$.
-/
theorem qh_z_theta_torsionFree_iso_v3 (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {V : Type*} [AddCommGroup V] [Module k V]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    (hz : IsElemRightTorsionFree (qhZ k p q) V)
    (hx : IsElemRightTorsion (qhX k p q) V)
    (hy : IsElemRightTorsion (qhY k p q) V) :
    let hp₀ := hp.ne_zero hm.ne'
    let hq₀ := hq.ne_zero hn.ne'
    let hfin := isOfFinOrder_mul_of_isPrimitiveRoot hm hn hp hq
    ∃ lam : k, lam ≠ 0 ∧
      Nonempty (qhV3 hp₀ hq₀ hpq hfin lam ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V) := by
  classical
  have hp₀ := hp.ne_zero hm.ne'; have hq₀ := hq.ne_zero hn.ne'
  have hl := Nat.lcm_pos hm hn; have hfin := isOfFinOrder_mul_of_isPrimitiveRoot hm hn hp hq
  have _ := qh_simple_finiteDimensional (V := V) hm hn hp hq hpq
  have _ := IsSimpleModule.nontrivial (QuantumHeisenberg k p q)ᵐᵒᵖ V
  rcases qhX_dichotomy (V := V) hm hn hp hq hpq with ⟨hxtf, _⟩ | ⟨_, hxkill⟩
  · exact absurd ⟨hx, hxtf⟩ (qh_not_both_torsion_torsionFree (qhX k p q))
  rcases qhY_dichotomy (V := V) hm hn hp hq hpq with ⟨hytf, _⟩ | ⟨_, hykill⟩
  · exact absurd ⟨hy, hytf⟩ (qh_not_both_torsion_torsionFree (qhY k p q))
  obtain ⟨w, hw0, hwx, lam, hlam0, hwz⟩ := qh_ker_qhX_eigenvector hxkill hz
  have hex : ∃ t : ℕ, 0 < t ∧ op (qhY k p q ^ t) • w = 0 := ⟨Nat.lcm m n, hl, hykill w⟩
  let r := Nat.find hex
  have hr_spec := Nat.find_spec hex
  have hr_ne (j : ℕ) (hj : j < r) : op (qhY k p q ^ j) • w ≠ 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using hw0
    · exact fun h0 ↦ Nat.find_min hex hj ⟨hj0, h0⟩
  have hrx : op (qhX k p q) • op (qhY k p q ^ r) • w = 0 := by rw [hr_spec.2, smul_zero]
  rw [← mul_smul (op (qhX k p q)), ← op_mul, qhY_pow_mul_qhX hp₀ r, op_add, add_smul, op_smul,
    IsScalarTower.smul_assoc, op_mul, mul_smul, hwx, smul_zero, smul_zero, zero_add, op_smul,
    IsScalarTower.smul_assoc, op_mul, mul_smul, hwz, qh_op_smul_smul, smul_smul] at hrx
  have hpq_r : pqNumber p q r = 0 := by
    rcases smul_eq_zero.mp hrx with hcoeff | hvec
    · exact (mul_eq_zero.mp hcoeff).resolve_right hlam0
    · exact absurd hvec (hr_ne (r - 1) (Nat.sub_lt hr_spec.1 Nat.one_pos))
  have hs_dvd : orderOf (p * q) ∣ r :=
    orderOf_dvd_of_pow_eq_one ((pqNumber_eq_zero_iff hp₀ hpq).mp hpq_r)
  have hs_le : orderOf (p * q) ≤ r := Nat.le_of_dvd hr_spec.1 hs_dvd
  have hyz (j : ℕ) : op (qhZ k p q) • op (qhY k p q ^ j) • w =
      ((p⁻¹) ^ j * lam) • (op (qhY k p q ^ j) • w) := qhZ_smul_qhY_pow hp₀ hwz j
  have hyx (j : ℕ) (hj : 0 < j) : op (qhX k p q) • op (qhY k p q ^ j) • w =
      (lam * pqNumber p q j) • (op (qhY k p q ^ (j - 1)) • w) := by
    rw [← mul_smul (op (qhX k p q)), ← op_mul, qhY_pow_mul_qhX hp₀ j, op_add, add_smul, op_smul,
      IsScalarTower.smul_assoc, op_mul, mul_smul, hwx, smul_zero, smul_zero, zero_add, op_smul,
      IsScalarTower.smul_assoc, op_mul, mul_smul, hwz, qh_op_smul_smul, smul_smul, mul_comm]
  have hr_eq : r = orderOf (p * q) := by
    by_contra hne
    have hs_lt : orderOf (p * q) < r := lt_of_le_of_ne hs_le (Ne.symm hne)
    let vt : ℕ → V := fun t ↦ op (qhY k p q ^ (orderOf (p * q) + t)) • w
    let S := Submodule.span k (Set.range vt)
    have hcl (a : QuantumHeisenberg k p q) (ha : ∀ t, op a • vt t ∈ S) (u : V) (hu : u ∈ S) :
        op a • u ∈ S :=
      Submodule.span_induction (fun _ ⟨t, ht⟩ ↦ ht ▸ ha t) (by rw [smul_zero]; exact S.zero_mem)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add]; exact S.add_mem h₁ h₂)
        (fun c _ _ h ↦ by rw [qh_op_smul_smul]; exact S.smul_mem c h) hu
    let W : Submodule (QuantumHeisenberg k p q)ᵐᵒᵖ V :=
      { carrier := S
        zero_mem' := S.zero_mem
        add_mem' := S.add_mem
        smul_mem' := fun u x hx ↦ by
          obtain ⟨u₀, rfl⟩ := op_surjective u
          induction u₀ using qhInduction generalizing x with
          | hAlg c => rw [← MulOpposite.algebraMap_apply, algebraMap_smul]; exact S.smul_mem c hx
          | hX =>
            refine hcl (qhX k p q) (fun t ↦ ?_) x hx
            dsimp only [vt]
            rcases t with _ | t
            · rw [add_zero, hyx _ hfin.orderOf_pos, pqNumber_orderOf_eq_zero hp₀ hpq, mul_zero,
                zero_smul]
              exact S.zero_mem
            · rw [hyx _ (by omega), show orderOf (p * q) + (t + 1) - 1 = orderOf (p * q) + t by
                omega]
              exact S.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
          | hY =>
            refine hcl (qhY k p q) (fun t ↦ ?_) x hx
            dsimp only [vt]; rw [← mul_smul, ← op_mul, ← pow_succ, add_assoc]
            exact Submodule.subset_span ⟨t + 1, rfl⟩
          | hZ =>
            refine hcl (qhZ k p q) (fun t ↦ ?_) x hx
            dsimp only [vt]; rw [hyz]
            exact S.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
          | hAdd a b ha hb => rw [op_add, add_smul]; exact S.add_mem (ha x hx) (hb x hx)
          | hMul a b ha hb => rw [op_mul, mul_smul]; exact hb _ (ha x hx) }
    have hW : W ≠ ⊥ := fun hb ↦ hr_ne (orderOf (p * q)) hs_lt <| by
      have hm : vt 0 ∈ W := Submodule.subset_span ⟨0, rfl⟩
      rw [hb] at hm; simpa [vt] using hm
    have hwW : w ∈ W := (eq_bot_or_eq_top W).resolve_left hW ▸ Submodule.mem_top
    have hkill_rs : op (qhY k p q ^ (r - orderOf (p * q))) • w = 0 :=
      Submodule.span_induction
        (fun _ ⟨t, ht⟩ ↦ by
          rw [← ht]; dsimp only [vt]
          rw [← mul_smul, ← op_mul, ← pow_add,
            show orderOf (p * q) + t + (r - orderOf (p * q)) = r + t by omega, pow_add,
            op_mul, mul_smul, hr_spec.2, smul_zero])
        (smul_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add, h₁, h₂, add_zero])
        (fun c _ _ h ↦ by rw [qh_op_smul_smul, h, smul_zero]) hwW
    exact hr_ne (r - orderOf (p * q)) (Nat.sub_lt hr_spec.1 hfin.orderOf_pos) hkill_rs
  have hys_zero : op (qhY k p q ^ orderOf (p * q)) • w = 0 := hr_eq ▸ hr_spec.2
  let b := qhV3.basis hp₀ hq₀ hpq hfin lam
  let f₀ : qhV3 hp₀ hq₀ hpq hfin lam →ₗ[k] V := b.constr k fun i ↦ op (qhY k p q ^ i.val) • w
  have hf₀ (i : Fin (orderOf (p * q))) :
      f₀ (qhV3.vec hp₀ hq₀ hpq hfin lam i) = op (qhY k p q ^ i.val) • w := by
    rw [← qhV3_basis_apply, Module.Basis.constr_basis]
  have hgen (a : QuantumHeisenberg k p q)
      (hb : ∀ i : Fin (orderOf (p * q)),
        f₀ (op a • qhV3.vec hp₀ hq₀ hpq hfin lam i) =
          op a • f₀ (qhV3.vec hp₀ hq₀ hpq hfin lam i)) :
      ∀ u, f₀ (op a • u) = op a • f₀ u :=
    qh_map_op_of_basis b f₀ a fun i ↦ by dsimp only [b]; rw [qhV3_basis_apply]; exact hb i
  let φ : qhV3 hp₀ hq₀ hpq hfin lam →ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V :=
    qhRightLinearMapOfGenerators f₀
      (hgen (qhX k p q) fun i ↦ by
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · have hzero : i = ⟨0, hfin.orderOf_pos⟩ := Fin.ext hi0
          rw [hzero, qhV3_op_qhX_zero, map_zero, hf₀]; simpa using hwx.symm
        · rw [qhV3_op_qhX, map_smul, hf₀, hf₀, hyx i.val hipos, qhFinPrev_val_pos hfin.orderOf_pos
            hipos])
      (hgen (qhY k p q) fun i ↦ by
        by_cases hi : i.val + 1 < orderOf (p * q)
        · rw [qhV3_op_qhY_of_lt hi, hf₀, hf₀, ← mul_smul, ← op_mul, ← pow_succ]
        · have him : i.val + 1 = orderOf (p * q) := by have := i.isLt; omega
          have hlast : i = ⟨orderOf (p * q) - 1, Nat.sub_lt hfin.orderOf_pos Nat.one_pos⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hlast, qhV3_op_qhY_last, map_zero, hf₀, ← mul_smul, ← op_mul, ← pow_succ,
            show (orderOf (p * q) - 1) + 1 = orderOf (p * q) by have := hfin.orderOf_pos; omega,
            hys_zero])
      (hgen (qhZ k p q) fun i ↦ by
        rw [qhV3_op_qhZ, map_smul, hf₀, hyz i.val])
  have _ := qhV3_isSimpleModule hp₀ hq₀ hpq hfin hlam0
  have hφ0 : φ (qhV3.vec hp₀ hq₀ hpq hfin lam ⟨0, hfin.orderOf_pos⟩) ≠ 0 := by
    rw [qhRightLinearMapOfGenerators_apply, hf₀]; simpa using hw0
  exact ⟨lam, hlam0, qh_simple_equiv_of_nonzero_hom φ hφ0⟩

/-- **Theorem 6.1**: over an algebraically closed field $k$, every simple
$z, \theta$-torsionfree right $\mathcal{H}_{p,q}$-module $\mathcal{N}$ (for primitive $m$-th and
$n$-th roots of unity $p, q$ with $p q \ne 1$) is classified by its $x, y$-torsion behavior into
$\mathcal{V}_1(\mu, \lambda, \gamma)$, $\mathcal{V}_2(\mu, \lambda)$, or
$\mathcal{V}_3(\lambda)$. -/
theorem qh_zTorsionFree_thetaTorsionFree_classification (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1)
    {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    (hz : IsElemRightTorsionFree (qhZ k p q) V)
    (htheta : IsElemRightTorsionFree (qhTheta k p q) V) :
    (IsElemRightTorsionFree (qhX k p q) V →
      ∃ (μ lam γ : k) (hμ : μ ≠ 0), lam ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (qhV1 hm hn hp hq hpq μ lam γ hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V)) ∧
    (IsElemRightTorsion (qhX k p q) V → IsElemRightTorsionFree (qhY k p q) V →
      ∃ (μ lam : k) (hμ : μ ≠ 0), lam ≠ 0 ∧
        Nonempty (qhV2 hm hn hp hq hpq μ lam hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V)) ∧
    (IsElemRightTorsion (qhX k p q) V → IsElemRightTorsion (qhY k p q) V →
      let hp₀ := hp.ne_zero hm.ne'
      let hq₀ := hq.ne_zero hn.ne'
      let hfin := isOfFinOrder_mul_of_isPrimitiveRoot hm hn hp hq
      ∃ lam : k, lam ≠ 0 ∧
        Nonempty (qhV3 hp₀ hq₀ hpq hfin lam ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V)) :=
  ⟨fun hx ↦ qh_z_theta_torsionFree_iso_v1 hm hn hp hq hpq hz htheta hx,
   fun hx hy ↦ qh_z_theta_torsionFree_iso_v2 hm hn hp hq hpq hz hx hy,
   fun hx hy ↦ qh_z_theta_torsionFree_iso_v3 hm hn hp hq hpq hz hx hy⟩

/-- Exhaustive disjunctive form of **Theorem 6.1**: every simple
$z, \theta$-torsionfree right $\mathcal{H}_{p,q}$-module is isomorphic to one of
$\mathcal{V}_1(\mu, \lambda, \gamma)$, $\mathcal{V}_2(\mu, \lambda)$, or
$\mathcal{V}_3(\lambda)$. -/
theorem qh_zTorsionFree_thetaTorsionFree_exhaustive (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1)
    {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    (hz : IsElemRightTorsionFree (qhZ k p q) V)
    (htheta : IsElemRightTorsionFree (qhTheta k p q) V) :
    (∃ (μ lam γ : k) (hμ : μ ≠ 0), lam ≠ 0 ∧ γ ≠ 0 ∧
      Nonempty (qhV1 hm hn hp hq hpq μ lam γ hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V)) ∨
    (∃ (μ lam : k) (hμ : μ ≠ 0), lam ≠ 0 ∧
      Nonempty (qhV2 hm hn hp hq hpq μ lam hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V)) ∨
    (let hp₀ := hp.ne_zero hm.ne'
     let hq₀ := hq.ne_zero hn.ne'
     let hfin := isOfFinOrder_mul_of_isPrimitiveRoot hm hn hp hq
     ∃ lam : k, lam ≠ 0 ∧
       Nonempty (qhV3 hp₀ hq₀ hpq hfin lam ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V)) := by
  rcases qhX_dichotomy (V := V) hm hn hp hq hpq with ⟨hxtf, _⟩ | ⟨hxt, _⟩
  · exact Or.inl (qh_z_theta_torsionFree_iso_v1 hm hn hp hq hpq hz htheta hxtf)
  · rcases qhY_dichotomy (V := V) hm hn hp hq hpq with ⟨hytf, _⟩ | ⟨hyt, _⟩
    · exact Or.inr (Or.inl (qh_z_theta_torsionFree_iso_v2 hm hn hp hq hpq hz hxt hytf))
    · exact Or.inr (Or.inr (qh_z_theta_torsionFree_iso_v3 hm hn hp hq hpq hz hxt hyt))

/-- Complete classification of **all** simple right $\mathcal{H}_{p,q}$-modules over an
algebraically closed field $k$ (combining Subsections 6.1, 6.2, and 6.3). -/
theorem qh_simpleModule_complete_classification (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1)
    {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V] :
    (IsElemRightTorsion (qhZ k p q) V ∧
      (IsElemRightTorsion (qhX k p q) V ∨ IsElemRightTorsion (qhY k p q) V →
        Module.finrank k V = 1) ∧
      (IsElemRightTorsionFree (qhX k p q) V ∧ IsElemRightTorsionFree (qhY k p q) V →
        Module.finrank k V = n) ∧
      (Module.finrank k V = 1 ∨ Module.finrank k V = n)) ∨
    (IsElemRightTorsion (qhTheta k p q) V ∧
      (IsElemRightTorsion (qhX k p q) V ∨ IsElemRightTorsion (qhY k p q) V →
        Module.finrank k V = 1) ∧
      (IsElemRightTorsionFree (qhX k p q) V ∧ IsElemRightTorsionFree (qhY k p q) V →
        Module.finrank k V = m) ∧
      (Module.finrank k V = 1 ∨ Module.finrank k V = m)) ∨
    (IsElemRightTorsionFree (qhZ k p q) V ∧ IsElemRightTorsionFree (qhTheta k p q) V ∧
      ((∃ (μ lam γ : k) (hμ : μ ≠ 0), lam ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (qhV1 hm hn hp hq hpq μ lam γ hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V)) ∨
      (∃ (μ lam : k) (hμ : μ ≠ 0), lam ≠ 0 ∧
        Nonempty (qhV2 hm hn hp hq hpq μ lam hμ ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V)) ∨
      (let hp₀ := hp.ne_zero hm.ne'
       let hq₀ := hq.ne_zero hn.ne'
       let hfin := isOfFinOrder_mul_of_isPrimitiveRoot hm hn hp hq
       ∃ lam : k, lam ≠ 0 ∧
         Nonempty (qhV3 hp₀ hq₀ hpq hfin lam ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] V)))) := by
  have hp₀ := hp.ne_zero hm.ne'
  have hq₀ := hq.ne_zero hn.ne'
  rcases isSimpleModule_normal_dichotomy (M := V) (isNormalElement_qhZ (q := q) hp₀) with
    ⟨hzt, _⟩ | ⟨hztf, _⟩
  · exact Or.inl ⟨hzt, qh_zTorsion_isSimpleModule_finrank hp₀ hn hq hzt⟩
  · rcases isSimpleModule_normal_dichotomy (M := V) (isNormalElement_qhTheta hp₀ hq₀) with
      ⟨htt, _⟩ | ⟨httf, _⟩
    · exact Or.inr (Or.inl ⟨htt, qh_thetaTorsion_isSimpleModule_finrank hq₀ hm hp htt⟩)
    · exact Or.inr (Or.inr ⟨hztf, httf,
        qh_zTorsionFree_thetaTorsionFree_exhaustive hm hn hp hq hpq hztf httf⟩)

end CaseAnalysis

/-! ### 3. Theorem 6.2 and Corollary 6.1 -/

section MaximalDimensional

variable {k : Type*} [Field k] [IsAlgClosed k] {p q : k} {m n : ℕ}

/-- **Theorem 6.2**: when $m \nmid n$, $n \nmid m$, and
$\mathrm{ord}(pq) = \mathrm{lcm}(m, n)$, a simple right $\mathcal{H}_{p,q}$-module $V$ has
maximal dimension $\dim_k V = \mathrm{PI\text{-}deg}(\mathcal{H}_{p,q})$ if and only if $V$ is
$z, \theta$-torsionfree. -/
theorem qh_finrank_eq_piDegree_iff_z_theta_torsionFree (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1)
    (hmn : ¬ m ∣ n) (hnm : ¬ n ∣ m) (hord : orderOf (p * q) = Nat.lcm m n)
    {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V] :
    Module.finrank k V = Algebra.piDegree (QuantumHeisenberg k p q) ↔
      IsElemRightTorsionFree (qhZ k p q) V ∧ IsElemRightTorsionFree (qhTheta k p q) V := by
  have hp₀ := hp.ne_zero hm.ne'
  have hq₀ := hq.ne_zero hn.ne'
  have hpi : Algebra.piDegree (QuantumHeisenberg k p q) = Nat.lcm m n :=
    qh_piDegree_eq hm hn hp hq hpq
  have hm1 : 1 < m := by
    rcases Nat.eq_or_lt_of_le hm with rfl | hgt
    · exact absurd (one_dvd n) hmn
    · exact hgt
  have hn1 : 1 < n := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · exact absurd (one_dvd m) hnm
    · exact hgt
  have hl1 : 1 < Nat.lcm m n :=
    lt_of_lt_of_le hm1 (Nat.le_of_dvd (Nat.lcm_pos hm hn) (Nat.dvd_lcm_left m n))
  rw [hpi]
  constructor
  · intro hdim
    have hztf : IsElemRightTorsionFree (qhZ k p q) V := by
      rcases isSimpleModule_normal_dichotomy (M := V) (isNormalElement_qhZ (q := q) hp₀) with
        ⟨hzt, _⟩ | ⟨hztf, _⟩
      · exfalso
        rcases (qh_zTorsion_isSimpleModule_finrank hp₀ hn hq hzt).2.2 with h1 | hn'
        · omega
        · exact hmn ((hdim.symm.trans hn') ▸ Nat.dvd_lcm_left m n)
      · exact hztf
    have httf : IsElemRightTorsionFree (qhTheta k p q) V := by
      rcases isSimpleModule_normal_dichotomy (M := V) (isNormalElement_qhTheta hp₀ hq₀) with
        ⟨htt, _⟩ | ⟨httf, _⟩
      · exfalso
        rcases (qh_thetaTorsion_isSimpleModule_finrank hq₀ hm hp htt).2.2 with h1 | hm'
        · omega
        · exact hnm ((hdim.symm.trans hm') ▸ Nat.dvd_lcm_right m n)
      · exact httf
    exact ⟨hztf, httf⟩
  · rintro ⟨hztf, httf⟩
    rcases qh_zTorsionFree_thetaTorsionFree_exhaustive hm hn hp hq hpq hztf httf with
      ⟨μ, lam, γ, hμ, _, _, ⟨e⟩⟩ | ⟨μ, lam, hμ, _, ⟨e⟩⟩ | ⟨lam, _, ⟨e⟩⟩
    · rw [← qh_finrank_eq_of_op_linearEquiv e, qhV1_finrank]
    · rw [← qh_finrank_eq_of_op_linearEquiv e, qhV2_finrank]
    · rw [← qh_finrank_eq_of_op_linearEquiv e, qhV3_finrank, hord]

end MaximalDimensional

/-- Non-vacuity witness for **Theorem 6.2**: over every algebraically closed field $k$, there
exist $m, n \ge 2$ and primitive roots $p, q \in k$ satisfying $m \nmid n$, $n \nmid m$,
$p q \ne 1$, $\mathrm{ord}(pq) = \mathrm{lcm}(m, n)$, and the equivalence of
`qh_finrank_eq_piDegree_iff_z_theta_torsionFree`. -/
theorem qh_exists_nondividing_maxOrder_characterization (k : Type*) [Field k] [IsAlgClosed k] :
    ∃ (m n : ℕ) (p q : k), 0 < m ∧ 0 < n ∧ IsPrimitiveRoot p m ∧ IsPrimitiveRoot q n ∧
      p * q ≠ 1 ∧ ¬ m ∣ n ∧ ¬ n ∣ m ∧ orderOf (p * q) = Nat.lcm m n ∧
      ∀ (V : Type*) [AddCommGroup V] [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
        [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
        [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V],
        Module.finrank k V = Algebra.piDegree (QuantumHeisenberg k p q) ↔
          IsElemRightTorsionFree (qhZ k p q) V ∧ IsElemRightTorsionFree (qhTheta k p q) V := by
  obtain ⟨m, n, p, q, hm2, hn2, hmn, hnm, hp_ord, hq_ord, hpq, hord⟩ :=
    exists_roots_nondividing_maxOrder k
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hp : IsPrimitiveRoot p m := (IsPrimitiveRoot.iff_orderOf).mpr hp_ord
  have hq : IsPrimitiveRoot q n := (IsPrimitiveRoot.iff_orderOf).mpr hq_ord
  exact ⟨m, n, p, q, hm, hn, hp, hq, hpq, hmn, hnm, hord, fun V _ _ _ _ _ ↦
    qh_finrank_eq_piDegree_iff_z_theta_torsionFree hm hn hp hq hpq hmn hnm hord⟩

/-- **Corollary 6.1(1)**: if $\mathrm{ord}(p) = m$ and $\mathrm{ord}(q) = n$ satisfy $m \mid n$
(with $p q \ne 1$), then there exists a $z$-torsion, $x, y$-torsionfree simple right
$\mathcal{H}_{p,q}$-module of maximal dimension
$\dim_k V = \mathrm{PI\text{-}deg}(\mathcal{H}_{p,q})$. -/
theorem qh_exists_zTorsion_maximal_of_dvd.{u} (k : Type u) [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) (hdvd : m ∣ n) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V)
      (_ : IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V),
      FiniteDimensional k V ∧ IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V ∧
        IsElemRightTorsion (qhZ k p q) V ∧ IsElemRightTorsionFree (qhX k p q) V ∧
        IsElemRightTorsionFree (qhY k p q) V ∧
        Module.finrank k V = Algebra.piDegree (QuantumHeisenberg k p q) := by
  obtain ⟨V, h1, h2, h3, h4, hfin, hsimp, hz, hx, hy, hdim⟩ :=
    qh_exists_zTorsion_simpleModule_finrank_eq k p hn hq
  refine ⟨V, h1, h2, h3, h4, hfin, hsimp, hz, hx, hy, ?_⟩
  rw [hdim, qh_piDegree_eq hm hn hp hq hpq,
    Nat.dvd_antisymm (Nat.lcm_dvd hdvd dvd_rfl) (Nat.dvd_lcm_right m n)]

/-- **Corollary 6.1(2)**: if $\mathrm{ord}(p) = m$ and $\mathrm{ord}(q) = n$ satisfy $n \mid m$
(with $p q \ne 1$), then there exists a $\theta$-torsion, $x, y$-torsionfree simple right
$\mathcal{H}_{p,q}$-module of maximal dimension
$\dim_k V = \mathrm{PI\text{-}deg}(\mathcal{H}_{p,q})$. -/
theorem qh_exists_thetaTorsion_maximal_of_dvd.{u} (k : Type u) [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) (hdvd : n ∣ m) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V)
      (_ : IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V),
      FiniteDimensional k V ∧ IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V ∧
        IsElemRightTorsion (qhTheta k p q) V ∧ IsElemRightTorsionFree (qhX k p q) V ∧
        IsElemRightTorsionFree (qhY k p q) V ∧
        Module.finrank k V = Algebra.piDegree (QuantumHeisenberg k p q) := by
  obtain ⟨V, h1, h2, h3, h4, hfin, hsimp, hth, hx, hy, hdim⟩ :=
    qh_exists_thetaTorsion_simpleModule_finrank_eq k q hm hp
  refine ⟨V, h1, h2, h3, h4, hfin, hsimp, hth, hx, hy, ?_⟩
  rw [hdim, qh_piDegree_eq hm hn hp hq hpq,
    Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl hdvd) (Nat.dvd_lcm_left m n)]

end Papers.arxiv_2402_03793

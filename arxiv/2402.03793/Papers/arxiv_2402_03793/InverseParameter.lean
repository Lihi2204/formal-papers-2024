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
public import PaperLib.Algebra.PolynomialIdentity.Posner
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2402_03793.Defs
public import Papers.arxiv_2402_03793.QuotientsAndPI
public import Papers.arxiv_2402_03793.SimpleModuleHelpers

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Trace

/-!
# The Inverse Parameter Case $\mathcal{H}'_q = \mathcal{H}_{q^{-1}, q}$

Formalizes Section 9 of Bera, Mandal, and Nandy (`arXiv:2402.03793v1`) under standard Lean
axioms: $(p,q)$-number specialization, $z$-torsion and $z$-torsionfree simple modules, pos-char
PI degree (`qhInvV1`, `qhInvV3`), char-zero `qhInvPolyMod` and non-PI, erratum, and Prop. 9.1.
-/

public noncomputable section
namespace Papers.arxiv_2402_03793
open scoped TensorProduct
open MulOpposite (op op_add op_mul op_one op_smul op_sub op_surjective)

/-! ### 1. $(p,q)$-number specialization and $z$-torsion simple modules -/

/-- Specialization of the $(p, q)$-number at $p = q^{-1}$: $[r]_{q^{-1}, q} = r q^{r-1}$. -/
theorem qhInv_pqNumber {k : Type*} [Field k] (q : k) (r : ℕ) :
    pqNumber q⁻¹ q r = (r : k) * q ^ (r - 1) := pqNumber_inv_left q r

/-- Over alg. closed $k$, a simple $z$-torsion $\mathcal{H}'_q$-module has dim $1$ or $n$. -/
theorem qhInv_zTorsion_isSimpleModule_finrank {k : Type*} [Field k] [IsAlgClosed k] {q : k}
    (hq0 : q ≠ 0) {n : ℕ} (hn : 0 < n) (hq : IsPrimitiveRoot q n) {V : Type*} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V]
    (hz : IsElemRightTorsion (qhZ k q⁻¹ q) V) :
    (IsElemRightTorsion (qhX k q⁻¹ q) V ∨ IsElemRightTorsion (qhY k q⁻¹ q) V →
      Module.finrank k V = 1) ∧
    (IsElemRightTorsionFree (qhX k q⁻¹ q) V ∧ IsElemRightTorsionFree (qhY k q⁻¹ q) V →
      Module.finrank k V = n) ∧ (Module.finrank k V = 1 ∨ Module.finrank k V = n) :=
  qh_zTorsion_isSimpleModule_finrank (inv_ne_zero hq0) hn hq hz

/-! ### 2. Case 1: Positive characteristic, center, PI property, and simple modules -/

/-- In char `ringChar k > 0`, `ringChar k` does not divide order `n > 0` of primitive root `q`. -/
theorem qhInv_char_not_dvd {k : Type*} [Field k] {q : k} {n : ℕ} (hchar : 0 < ringChar k)
    (hn : 0 < n) (hq : IsPrimitiveRoot q n) : ¬ ringChar k ∣ n := by
  rintro ⟨m, hm⟩; have _ : NeZero (ringChar k) := ⟨hchar.ne'⟩
  have _ : CharP k (ringChar k) := ringChar.charP k
  have hp := CharP.char_is_prime_of_pos k (ringChar k)
  have hdvd := (hq.pow_eq_one_iff_dvd m).mp <| sub_eq_zero.mp <| eq_zero_of_pow_eq_zero
    (n := ringChar k) (by rw [sub_pow_char, one_pow, ← pow_mul, mul_comm, ← hm, hq.pow_eq_one,
      sub_self])
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm; omega
  have := Nat.le_of_dvd hm0 hdvd; have := hp.out.two_le; nlinarith

/-- If $q \ne 0$ and $q^n = 1$, then $z^n \in Z(\mathcal{H}'_q)$. -/
theorem qhInv_z_pow_mem_center {k : Type*} [Field k] {q : k} {n : ℕ} (hq0 : q ≠ 0)
    (hqn : q ^ n = 1) : qhZ k q⁻¹ q ^ n ∈ Subalgebra.center k (QuantumHeisenberg k q⁻¹ q) :=
  qhZ_pow_mem_center (inv_ne_zero hq0) (by rw [inv_pow, hqn, inv_one])

/-- If $q^n = 1$, then $x^{n \cdot \mathrm{char}(k)} \in Z(\mathcal{H}'_q)$. -/
theorem qhInv_x_pow_mem_center {k : Type*} [Field k] {q : k} {n : ℕ} (hqn : q ^ n = 1) :
    qhX k q⁻¹ q ^ (n * ringChar k) ∈ Subalgebra.center k (QuantumHeisenberg k q⁻¹ q) := by
  have h1 : q ^ (n * ringChar k) = 1 := by rw [pow_mul, hqn, one_pow]
  rw [qhMemCenter_iff]; refine ⟨by rw [← pow_succ, ← pow_succ'], ?_,
    by rw [qh_smul_pow_comm qhZ_mul_qhX _, inv_inv, h1, one_smul]⟩
  rw [qhY_mul_qhX_pow, h1, qhInv_pqNumber, Nat.cast_mul, ringChar.Nat.cast_ringChar]; simp

/-- If $q \ne 0$ and $q^n = 1$, then $y^{n \cdot \mathrm{char}(k)} \in Z(\mathcal{H}'_q)$. -/
theorem qhInv_y_pow_mem_center {k : Type*} [Field k] {q : k} {n : ℕ} (hq0 : q ≠ 0)
    (hqn : q ^ n = 1) :
    qhY k q⁻¹ q ^ (n * ringChar k) ∈ Subalgebra.center k (QuantumHeisenberg k q⁻¹ q) := by
  have h1 : q ^ (n * ringChar k) = 1 := by rw [pow_mul, hqn, one_pow]
  rw [qhMemCenter_iff]; refine ⟨?_, by rw [← pow_succ, ← pow_succ'],
    by rw [qh_smul_pow_comm qhZ_mul_qhY _, inv_pow, h1, inv_one, one_smul]⟩
  rw [qhY_pow_mul_qhX (inv_ne_zero hq0), h1, qhInv_pqNumber, Nat.cast_mul,
    ringChar.Nat.cast_ringChar]; simp

/-- In positive char, when $q$ is a primitive $n$-th root of unity, $\mathcal{H}'_q$ is PI. -/
theorem qhInv_isPI_of_posChar {k : Type*} [Field k] {q : k} {n : ℕ} (hchar : 0 < ringChar k)
    (hn : 0 < n) (hq : IsPrimitiveRoot q n) : Algebra.IsPI k (QuantumHeisenberg k q⁻¹ q) := by
  classical
  have hq0 := hq.ne_zero hn.ne'; let np := n * ringChar k; have hnp := Nat.mul_pos hn hchar
  let zn := qhZ k q⁻¹ q ^ n; let xnp := qhX k q⁻¹ q ^ np; let ynp := qhY k q⁻¹ q ^ np
  let S := Set.range (algebraMap k (QuantumHeisenberg k q⁻¹ q)) ∪ {zn, xnp, ynp}
  let C := Subring.closure S; have hxc := qhInv_x_pow_mem_center hq.pow_eq_one
  have hyc := qhInv_y_pow_mem_center hq0 hq.pow_eq_one
  have hC : C ≤ Subring.center (QuantumHeisenberg k q⁻¹ q) := Subring.closure_le.mpr <| by
    rintro u (⟨a, rfl⟩ | rfl | rfl | rfl)
    · exact Subring.mem_center_iff.mpr fun _ ↦ (Algebra.commutes a _).symm
    exacts [qhInv_z_pow_mem_center hq0 hq.pow_eq_one, hxc, hyc]
  let B := qhPBWBasis (inv_ne_zero hq0) hq0
  have hs {u} (hu : u ∈ S) (t : ℕ) := C.pow_mem (Subring.subset_closure hu) t
  have _ : Module.Finite C (QuantumHeisenberg k q⁻¹ q) :=
    ⟨⟨Finset.univ.image fun t : Fin n × Fin np × Fin np ↦ B (t.1.1, t.2.1.1, t.2.2.1),
      eq_top_iff.mpr fun w _ ↦ by
        rw [← B.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
        refine Submodule.sum_mem _ fun ⟨i, j, r⟩ _ ↦ ?_
        let cC : C := ⟨algebraMap k _ (B.repr w (i, j, r)) * zn ^ (i / n) * xnp ^ (j / np) *
          ynp ^ (r / np), C.mul_mem (C.mul_mem (C.mul_mem (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
          (hs (by simp [S]) _)) (hs (by simp [S]) _)) (hs (by simp [S]) _)⟩
        have hxp := Subalgebra.mem_center_iff.mp (Subalgebra.pow_mem _ hxc (j / np))
        have hyp := Subalgebra.mem_center_iff.mp (Subalgebra.pow_mem _ hyc (r / np))
        rw [show B.repr w (i, j, r) • B (i, j, r) = cC • B (i % n, j % np, r % np) by
          change _ = algebraMap k _ _ * zn ^ (i / n) * xnp ^ (j / np) * ynp ^ (r / np) * _
          rw [Algebra.smul_def, qhPBWBasis_apply, qhPBWBasis_apply]
          conv_lhs => rhs; rw [← Nat.div_add_mod i n, ← Nat.div_add_mod j np,
            ← Nat.div_add_mod r np]
          simp only [pow_add, pow_mul, mul_assoc]
          rw [← mul_assoc (_ ^ (i % n)), hxp, mul_assoc (xnp ^ (j / np)), ← mul_assoc
            (_ ^ (j % np)), hyp, mul_assoc (ynp ^ (r / np)), ← mul_assoc (_ ^ (i % n)), hyp]
          simp only [mul_assoc]; rfl]
        exact Submodule.smul_mem _ _ <| Submodule.subset_span <| Finset.mem_coe.mpr <|
          Finset.mem_image.mpr ⟨(⟨i % n, Nat.mod_lt _ hn⟩, ⟨j % np, Nat.mod_lt _ hnp⟩,
            ⟨r % np, Nat.mod_lt _ hnp⟩), Finset.mem_univ _, rfl⟩⟩⟩
  exact Algebra.isPI_of_finite_subring_le_center k _ hC

private lemma qhInv_tower_of_actHom {k V : Type*} [Field k] {q : k} [AddCommGroup V] [Module k V]
    (act : (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ →ₐ[k] Module.End k V) :
    let _ : Module (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V := Module.compHom _ act.toRingHom
    IsScalarTower k (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V :=
  let _ : Module (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V := Module.compHom _ act.toRingHom
  ⟨fun a u v ↦ by change act (a • u) v = a • act u v; rw [map_smul, LinearMap.smul_apply]⟩

section InvHelpers
variable {k V : Type*} [Field k] {q : k} [AddCommGroup V] [Module k V]
  [Module (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V]
local notation "H'" => QuantumHeisenberg k q⁻¹ q
local notation "X'" => qhX k q⁻¹ q
local notation "Y'" => qhY k q⁻¹ q
local notation "Z'" => qhZ k q⁻¹ q

private def qhInvRightActEnd (x : H') : Module.End k V where
  toFun m := op x • m; map_add' := smul_add _; map_smul' a m := qh_op_smul_smul a x m

private lemma qhInv_center_act_scalar [IsAlgClosed k] [FiniteDimensional k V]
    [IsSimpleModule H'ᵐᵒᵖ V] {a : H'} (ha : a ∈ Subalgebra.center k H') :
    ∃ α : k, ∀ v : V, op a • v = α • v := by
  have _ := IsSimpleModule.nontrivial H'ᵐᵒᵖ V
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue (qhInvRightActEnd (V := V) a)
  obtain ⟨w, hw⟩ := hα.exists_hasEigenvector
  let K : Submodule H'ᵐᵒᵖ V :=
    { carrier := {v : V | op a • v = α • v}, zero_mem' := by simp
      add_mem' := fun h₁ h₂ ↦ by change _ = _; rw [smul_add, h₁, h₂, smul_add]
      smul_mem' := fun u v hv ↦ by
        obtain ⟨u₀, rfl⟩ := op_surjective u; change op a • op u₀ • v = α • op u₀ • v
        rw [← mul_smul, ← op_mul, Subalgebra.mem_center_iff.mp ha u₀, op_mul, mul_smul, hv,
          qh_op_smul_smul] }
  have hK : K ≠ ⊥ := fun hb ↦ hw.2 (by have hm : w ∈ K := hw.apply_eq_smul; rw [hb] at hm; exact hm)
  exact ⟨α, fun v ↦ ((eq_bot_or_eq_top K).resolve_left hK ▸ Submodule.mem_top : v ∈ K)⟩

private lemma qhInv_common_eigenvector [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (f g : Module.End k V) (hcomm : f ∘ₗ g = g ∘ₗ f) :
    ∃ v : V, v ≠ 0 ∧ ∃ α β : k, f v = α • v ∧ g v = β • v := by
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue f; obtain ⟨w, hw⟩ := hα.exists_hasEigenvector
  have _ : Nontrivial (f.eigenspace α) := Submodule.nontrivial_iff_ne_bot.mpr fun hb ↦
    hw.2 (by rw [← Submodule.mem_bot (R := k), ← hb]; exact hw.1)
  let gE : Module.End k (f.eigenspace α) := g.restrict fun v hv ↦
    Module.End.mem_eigenspace_iff.mpr <| by
      change (f ∘ₗ g) v = α • g v
      rw [hcomm, LinearMap.comp_apply, Module.End.mem_eigenspace_iff.mp hv, map_smul]
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue gE; obtain ⟨v, hv⟩ := hβ.exists_hasEigenvector
  exact ⟨v.1, fun h0 ↦ hv.2 (Subtype.ext h0), α, β,
    Module.End.mem_eigenspace_iff.mp v.2, congrArg Subtype.val hv.apply_eq_smul⟩

private lemma qhInv_sep_pow_natCast {n : ℕ} (hchar : 0 < ringChar k) (hn : 0 < n)
    (hq : IsPrimitiveRoot q n) {i j : Fin (n * ringChar k)} (hq_eq : q ^ i.val = q ^ j.val)
    (hk_eq : (i.val : k) = (j.val : k)) : i = j := by
  wlog hij : i.val ≤ j.val; · exact (this hchar hn hq hq_eq.symm hk_eq.symm (by omega)).symm
  have _ : NeZero (ringChar k) := ⟨hchar.ne'⟩; have _ : CharP k (ringChar k) := ringChar.charP k
  have hcop := ((CharP.char_is_prime_of_pos k (ringChar k)).out.coprime_iff_not_dvd.mpr
    (qhInv_char_not_dvd hchar hn hq)).symm
  have hq1 : q ^ (j.val - i.val) = 1 := mul_left_cancel₀ (pow_ne_zero i.val (hq.ne_zero hn.ne'))
    (by rw [← pow_add, Nat.add_sub_of_le hij, mul_one, hq_eq])
  have := Nat.eq_zero_of_dvd_of_lt (hcop.mul_dvd_of_dvd_of_dvd ((hq.pow_eq_one_iff_dvd _).mp hq1)
    ((ringChar.spec k _).mp (by rw [Nat.cast_sub hij, hk_eq, sub_self])))
    (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt); exact Fin.ext (by omega)

private lemma qhInv_fin_char_inj (hchar : 0 < ringChar k) {i j : Fin (ringChar k)}
    (hk : (i.val : k) = (j.val : k)) : i = j := by
  have h := qhInv_sep_pow_natCast (q := (1 : k)) hchar one_pos IsPrimitiveRoot.one
    (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) (by simp) hk
  have hv := congrArg Fin.val h; exact Fin.ext hv

private def qhSpanSubmodule {ι : Type*} (v : ι → V)
    (hx : ∀ i, op X' • v i ∈ Submodule.span k (Set.range v))
    (hy : ∀ i, op Y' • v i ∈ Submodule.span k (Set.range v))
    (hz : ∀ i, op Z' • v i ∈ Submodule.span k (Set.range v)) : Submodule H'ᵐᵒᵖ V :=
  let S := Submodule.span k (Set.range v)
  let cl (a : H') (ha : ∀ i, op a • v i ∈ S) (w : V) (hw : w ∈ S) : op a • w ∈ S :=
    Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ ha i) (by rw [smul_zero]; exact S.zero_mem)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add]; exact S.add_mem h₁ h₂)
      (fun c _ _ h ↦ by rw [qh_op_smul_smul]; exact S.smul_mem c h) hw
  { carrier := S, zero_mem' := S.zero_mem, add_mem' := S.add_mem
    smul_mem' := fun u w hw ↦ by
      obtain ⟨u₀, rfl⟩ := op_surjective u; induction u₀ using qhInduction generalizing w with
      | hAlg c => rw [← MulOpposite.algebraMap_apply, algebraMap_smul]; exact S.smul_mem c hw
      | hX => exact cl _ hx w hw | hY => exact cl _ hy w hw | hZ => exact cl _ hz w hw
      | hAdd a b ha hb => rw [op_add, add_smul]; exact S.add_mem (ha w hw) (hb w hw)
      | hMul a b ha hb => rw [op_mul, mul_smul]; exact hb _ (ha w hw) }

private lemma qhInv_exists_mem_of_diag_sum {d : ℕ} (u₁ u₂ : H') (v : Fin d → V) (α β : Fin d → k)
    (hu₁ : ∀ i, op u₁ • v i = α i • v i) (hu₂ : ∀ i, op u₂ • v i = β i • v i)
    (hsep : ∀ i j, α i = α j → β i = β j → i = j) (W : Submodule H'ᵐᵒᵖ V) {c : Fin d → k}
    (hc : ∃ t, c t ≠ 0) (hmem : ∑ t, c t • v t ∈ W) : ∃ i, v i ∈ W := by
  classical
  suffices h : ∀ (s : Finset (Fin d)) (f : Fin d → k), (∃ i ∈ s, f i ≠ 0) →
      ∑ t ∈ s, f t • v t ∈ W → ∃ i, v i ∈ W from
    let ⟨t, ht⟩ := hc; h Finset.univ c ⟨t, Finset.mem_univ t, ht⟩ hmem
  intro s; induction s using Finset.strongInduction with | H s ih =>
  intro f ⟨i, hi, hfi⟩ hfW; by_cases hex : ∃ j ∈ s, j ≠ i ∧ f j ≠ 0
  · obtain ⟨j, hj, hji, hfj⟩ := hex
    have hs (u : H') (δ : Fin d → k) (hu : ∀ x, op u • v x = δ x • v x) (hδ : δ j ≠ δ i) := by
      have hw := W.sub_mem (W.smul_mem (op u) hfW) (W.smul_mem (algebraMap k H'ᵐᵒᵖ (δ i)) hfW)
      simp only [algebraMap_smul, Finset.smul_sum, qh_op_smul_smul, hu, smul_smul,
        ← Finset.sum_sub_distrib, ← sub_smul] at hw
      rw [← Finset.add_sum_erase s _ hi, mul_comm (f i), sub_self, zero_smul, zero_add] at hw
      exact ih _ (Finset.erase_ssubset hi) _ ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, by
        rw [mul_comm (f j), ← sub_mul]; exact mul_ne_zero (sub_ne_zero.mpr hδ) hfj⟩ hw
    exact if hα : α j = α i then hs u₂ β hu₂ fun hβ ↦ hji (hsep j i hα hβ) else hs u₁ α hu₁ hα
  · push Not at hex; refine ⟨i, ?_⟩
    have hsum : ∑ t ∈ s, f t • v t = f i • v i :=
      Finset.sum_eq_single_of_mem i hi fun t ht hti ↦ by rw [hex t ht hti, zero_smul]
    rw [show v i = (f i)⁻¹ • ∑ t ∈ s, f t • v t by rw [hsum, smul_smul, inv_mul_cancel₀ hfi,
      one_smul], ← algebraMap_smul H'ᵐᵒᵖ]; exact W.smul_mem _ hfW

private lemma qhInv_finrank_of_two_diag [IsSimpleModule H'ᵐᵒᵖ V] {d : ℕ} (hd : 0 < d)
    (u₁ u₂ : H') (v : Fin d → V) (α β : Fin d → k) (hne : ∀ i, v i ≠ 0)
    (hu₁ : ∀ i, op u₁ • v i = α i • v i) (hu₂ : ∀ i, op u₂ • v i = β i • v i)
    (hsep : ∀ i j, α i = α j → β i = β j → i = j)
    (hx : ∀ i, op X' • v i ∈ Submodule.span k (Set.range v))
    (hy : ∀ i, op Y' • v i ∈ Submodule.span k (Set.range v))
    (hz : ∀ i, op Z' • v i ∈ Submodule.span k (Set.range v)) : Module.finrank k V = d := by
  have hli : LinearIndependent k v := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    by_contra hne_c; push Not at hne_c
    obtain ⟨i, hi⟩ := qhInv_exists_mem_of_diag_sum u₁ u₂ v α β hu₁ hu₂ hsep ⊥ hne_c
      (hc ▸ (⊥ : Submodule H'ᵐᵒᵖ V).zero_mem); exact hne i ((Submodule.mem_bot _).mp hi)
  let W := qhSpanSubmodule v hx hy hz
  have hW : W ≠ ⊥ := fun hb ↦ hne ⟨0, hd⟩ <| by
    have hm : v ⟨0, hd⟩ ∈ W := Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩; rwa [hb] at hm
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli (eq_top_iff.mpr fun w _ ↦
    ((eq_bot_or_eq_top W).resolve_left hW ▸ Submodule.mem_top : w ∈ W)).ge), Fintype.card_fin]

private lemma qhInv_isSimpleModule_of_two_diag {d : ℕ} (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k))
    (u₁ u₂ : H') (α β : Fin d → k)
    (hu₁ : ∀ i, op u₁ • e.symm (Pi.single i 1) = α i • e.symm (Pi.single i 1))
    (hu₂ : ∀ i, op u₂ • e.symm (Pi.single i 1) = β i • e.symm (Pi.single i 1))
    (hsep : ∀ i j, α i = α j → β i = β j → i = j)
    (hgen : ∀ (W : Submodule H'ᵐᵒᵖ V) i, e.symm (Pi.single i 1) ∈ W →
      ∀ j, e.symm (Pi.single j 1) ∈ W) : IsSimpleModule H'ᵐᵒᵖ V := by
  classical
  let v : Fin d → V := fun i ↦ e.symm (Pi.single i 1)
  have hne : v ⟨0, hd⟩ ≠ 0 := fun h ↦ by simpa [v] using congrArg (fun u ↦ e u ⟨0, hd⟩) h
  have hnt : Nontrivial (Submodule H'ᵐᵒᵖ V) :=
    ⟨⟨⊥, ⊤, fun h ↦ hne ((Submodule.mem_bot _).mp (h ▸ Submodule.mem_top))⟩⟩
  refine { toIsSimpleOrder := { exists_pair_ne := hnt.exists_pair_ne, eq_bot_or_eq_top := ?_ } }
  intro W; by_cases hW : W = ⊥; · exact Or.inl hW
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hW
  have hne_w : ∃ t, e w t ≠ 0 := by by_contra! h; exact hw0 (e.injective (by ext t; simp [h t]))
  obtain ⟨i, hiW⟩ := qhInv_exists_mem_of_diag_sum u₁ u₂ v α β hu₁ hu₂ hsep W hne_w
    (by dsimp only [v]; rwa [← qhFin_rep e w])
  refine Or.inr (Submodule.eq_top_iff'.mpr fun u ↦ ?_); rw [qhFin_rep e u]
  exact W.sum_mem fun j _ ↦ by rw [← algebraMap_smul H'ᵐᵒᵖ]; exact W.smul_mem _ (hgen W i hiW j)

private lemma qhZ_smul_qhX_pow (hq0 : q ≠ 0) {v₀ : V} {lam : k} (hv : op Z' • v₀ = lam • v₀)
    (j : ℕ) : op Z' • op (X' ^ j) • v₀ = ((q⁻¹) ^ j * lam) • op (X' ^ j) • v₀ := by
  have hzx : Z' * X' ^ j = q ^ j • (X' ^ j * Z') := by
    simpa [inv_inv] using qh_smul_pow_comm (qhZ_mul_qhX (k := k) (p := q⁻¹) (q := q)) j
  rw [← mul_smul, ← op_mul, show X' ^ j * Z' = (q⁻¹) ^ j • (Z' * X' ^ j) by
    rw [hzx, smul_smul, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, one_smul],
    op_smul, IsScalarTower.smul_assoc, op_mul, mul_smul, hv, qh_op_smul_smul, smul_smul]

private lemma qhZ_smul_qhY_pow (hq0 : q ≠ 0) {w : V} {lam : k} (hw : op Z' • w = lam • w)
    (j : ℕ) : op Z' • op (Y' ^ j) • w = (q ^ j * lam) • op (Y' ^ j) • w := by
  rw [← mul_smul, ← op_mul, show Y' ^ j * Z' = q ^ j • (Z' * Y' ^ j) by
    rw [qh_smul_pow_comm (qhZ_mul_qhY (k := k) (p := q⁻¹) (q := q)) j, smul_smul,
      ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_smul],
    op_smul, IsScalarTower.smul_assoc, op_mul, mul_smul, hw, qh_op_smul_smul, smul_smul]

private lemma qhInv_x_smul_qhY_pow (hq0 : q ≠ 0) {w : V} {lam : k} (hwx : op X' • w = 0)
    (hwz : op Z' • w = lam • w) (j : ℕ) :
    op X' • op (Y' ^ j) • w = ((j : k) * q ^ (j - 1) * lam) • op (Y' ^ (j - 1)) • w := by
  rcases j with _ | m; · simpa using hwx
  rw [← mul_smul, ← op_mul, qhY_pow_mul_qhX (inv_ne_zero hq0), qhInv_pqNumber, Nat.add_sub_cancel]
  simp only [op_add, add_smul, op_smul, IsScalarTower.smul_assoc, op_mul, mul_smul, hwx, hwz,
    smul_zero, zero_add, qh_op_smul_smul]

private lemma qhInv_ker_qhX_eigenvector [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    {np : ℕ} (hkill : ∀ v : V, op (X' ^ np) • v = 0) (hztf : IsElemRightTorsionFree Z' V) :
    ∃ w : V, w ≠ 0 ∧ op X' • w = 0 ∧ ∃ lam : k, lam ≠ 0 ∧ op Z' • w = lam • w := by
  let Xm := qhInvRightActEnd (V := V) X'; let K := LinearMap.ker Xm
  have hK : K ≠ ⊥ := fun hb ↦ by
    have hinj (w : V) (hw : Xm w = 0) : w = 0 := by have hm : w ∈ K := hw; rwa [hb] at hm
    have hpow : ∀ m (w : V), op (X' ^ m) • w = 0 → w = 0 := fun m ↦ Nat.rec (by simp)
      (fun _ ih w hw ↦ ih w (hinj _ (by rwa [pow_succ, op_mul, mul_smul] at hw))) m
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V); exact hv₀ (hpow np v₀ (hkill v₀))
  have _ : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  let ZK : Module.End k K := (qhInvRightActEnd (V := V) Z').restrict fun w hw ↦
    LinearMap.mem_ker.mpr <| by
    change op X' • op Z' • w = 0
    rw [← mul_smul, ← op_mul, qhZ_mul_qhX, inv_inv, op_smul, IsScalarTower.smul_assoc,
      op_mul, mul_smul, show op X' • w = 0 from hw, smul_zero, smul_zero]
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue ZK
  obtain ⟨w, hw⟩ := hlam.exists_hasEigenvector
  have hwz : op Z' • w.1 = lam • w.1 := congrArg Subtype.val hw.apply_eq_smul
  exact ⟨w.1, fun h0 ↦ hw.2 (Subtype.ext h0), w.2, lam, fun h0 ↦ hw.2 <| Subtype.ext <|
    isElemRightTorsionFree_iff.mp hztf w.1 ⟨1, by rw [pow_one, hwz, h0, zero_smul]⟩, hwz⟩

private lemma qhInv_zTorsionFree_alpha_ne_zero [IsAlgClosed k] [FiniteDimensional k V]
    [IsSimpleModule H'ᵐᵒᵖ V] {n : ℕ} (hchar : 0 < ringChar k) (hn : 0 < n)
    (hq : IsPrimitiveRoot q n) (hztf : IsElemRightTorsionFree Z' V) {α : k}
    (hα0 : α ≠ 0) (hα : ∀ v : V, op (X' ^ (n * ringChar k)) • v = α • v) :
    Module.finrank k V = n * ringChar k := by
  have _ := IsSimpleModule.nontrivial H'ᵐᵒᵖ V; have hq0 := hq.ne_zero hn.ne'
  have hnp := Nat.mul_pos hn hchar
  have hcomm : qhInvRightActEnd (V := V) Z' ∘ₗ qhInvRightActEnd (V := V) (X' * Y') =
      qhInvRightActEnd (V := V) (X' * Y') ∘ₗ qhInvRightActEnd (V := V) Z' :=
    LinearMap.ext fun v ↦ by
    change op Z' • op (X' * Y') • v = op (X' * Y') • op Z' • v
    rw [← mul_smul, ← op_mul, ← mul_smul, ← op_mul, mul_assoc X', qhY_mul_qhZ (inv_ne_zero hq0),
      inv_inv, mul_smul_comm, ← mul_assoc X', qhX_mul_qhZ (inv_ne_zero hq0), smul_mul_assoc,
      smul_smul, mul_inv_cancel₀ hq0, one_smul, mul_assoc]
  obtain ⟨v₀, hv₀, lam, γ, hv₀z, hv₀xy⟩ := qhInv_common_eigenvector _ _ hcomm
  change op Z' • v₀ = lam • v₀ at hv₀z; change op (X' * Y') • v₀ = γ • v₀ at hv₀xy
  have hlam0 : lam ≠ 0 := fun h0 ↦
    hv₀ (isElemRightTorsionFree_iff.mp hztf v₀ ⟨1, by rw [pow_one, hv₀z, h0, zero_smul]⟩)
  have hbz := qhZ_smul_qhX_pow hq0 hv₀z
  have hstep : X' * (X' * Y') = q⁻¹ • ((X' * Y') * X' - X' * Z') := by
    conv_lhs => rw [qhX_mul_qhY hq0, mul_smul_comm, mul_sub, ← mul_assoc]
  have hbxy (j : ℕ) : op (X' * Y') • op (X' ^ j) • v₀ =
      ((q⁻¹) ^ j * γ - (j : k) * (q⁻¹) ^ (j + 1) * lam) • op (X' ^ j) • v₀ := by
    induction j with
    | zero => simpa using hv₀xy
    | succ m ih =>
      rw [← mul_smul, ← op_mul, pow_succ, mul_assoc (X' ^ m), hstep, mul_smul_comm, op_smul,
        IsScalarTower.smul_assoc, mul_sub, op_sub, sub_smul, ← mul_assoc (X' ^ m), op_mul,
        mul_smul, op_mul, mul_smul, ih, qh_op_smul_smul, ← mul_smul, ← op_mul, ← pow_succ,
        show X' ^ m * (X' * Z') = X' ^ (m + 1) * Z' by rw [pow_succ, mul_assoc], op_mul,
        mul_smul, hbz (m + 1), smul_sub, smul_smul, smul_smul, ← sub_smul]
      congr 1; push_cast; simp only [pow_succ]; ring
  refine qhInv_finrank_of_two_diag hnp Z' (X' * Y') (fun i ↦ op (X' ^ i.val) • v₀)
    (fun i ↦ (q⁻¹) ^ i.val * lam) (fun i ↦ (q⁻¹) ^ i.val * γ - (i.val : k) * (q⁻¹) ^ (i.val + 1)
    * lam) (fun i hi ↦ hv₀ <| (smul_eq_zero.mp (by
      have h1 := congrArg (op (X' ^ (n * ringChar k - i.val)) • ·) hi
      rwa [smul_zero, ← mul_smul, ← op_mul, ← pow_add,
        Nat.add_sub_of_le i.isLt.le, hα] at h1)).resolve_left hα0)
    (fun i ↦ hbz i.val) (fun i ↦ hbxy i.val)
    (fun i j hz hxy ↦ by
      have hinv := mul_right_cancel₀ hlam0 hz
      rw [hinv, show (q⁻¹) ^ (i.val + 1) = (q⁻¹) ^ (j.val + 1) by
        rw [pow_succ', pow_succ', hinv]] at hxy
      have hsub := congrArg ((q⁻¹) ^ j.val * γ - ·) hxy
      simp only [sub_sub_cancel, mul_assoc] at hsub
      exact qhInv_sep_pow_natCast hchar hn hq (by simpa [inv_pow] using congrArg Inv.inv hinv)
        (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hq0)) hlam0) hsub))
    (fun i ↦ by
      rw [← mul_smul, ← op_mul, ← pow_succ]
      by_cases hlt : i.val + 1 < n * ringChar k; · exact Submodule.subset_span ⟨⟨_, hlt⟩, rfl⟩
      rw [show i.val + 1 = n * ringChar k by omega, hα]
      exact Submodule.smul_mem _ α (Submodule.subset_span ⟨⟨0, hnp⟩, by simp⟩))
    (fun i ↦ by
      rcases hval : i.val with _ | m
      · obtain rfl : i = ⟨0, hnp⟩ := Fin.ext hval
        let last : Fin (n * ringChar k) := ⟨n * ringChar k - 1, Nat.sub_lt hnp Nat.one_pos⟩
        have hy0 : op (X' * Y') • op (X' ^ last.val) • v₀ = α • op Y' • op (X' ^ 0) • v₀ := by
          rw [← mul_smul, ← op_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hnp, op_mul,
            mul_smul, hα, pow_zero, op_one, one_smul, qh_op_smul_smul]
        rw [← (inv_smul_eq_iff₀ hα0).mpr hy0, hbxy]
        exact Submodule.smul_mem _ _ <| Submodule.smul_mem _ _ <| Submodule.subset_span ⟨last, rfl⟩
      · rw [show op Y' • op (X' ^ (m + 1)) • v₀ = op (X' * Y') • op (X' ^ m) • v₀ by
          rw [← mul_smul, ← op_mul, pow_succ, mul_assoc, op_mul, mul_smul], hbxy]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩))
    fun i ↦ by rw [hbz]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma qhInv_finrank_of_qhY_pow [IsSimpleModule H'ᵐᵒᵖ V] (hq0 : q ≠ 0) {d : ℕ} (hd : 0 < d)
    {w : V} {lam : k} (hwx : op X' • w = 0) (hwz : op Z' • w = lam • w)
    (hne : ∀ j < d, op (Y' ^ j) • w ≠ 0)
    (hlast : op (Y' ^ d) • w ∈ Submodule.span k (Set.range fun i : Fin d ↦ op (Y' ^ i.val) • w))
    (hsep : ∀ i j : Fin d, q ^ i.val * lam = q ^ j.val * lam →
      ((i.val : k) + 1) * q ^ i.val * lam = ((j.val : k) + 1) * q ^ j.val * lam → i = j) :
    Module.finrank k V = d :=
  qhInv_finrank_of_two_diag hd Z' (Y' * X') (fun i ↦ op (Y' ^ i.val) • w)
    (fun i ↦ q ^ i.val * lam) (fun i ↦ ((i.val : k) + 1) * q ^ i.val * lam)
    (fun i ↦ hne i.val i.isLt) (fun i ↦ qhZ_smul_qhY_pow hq0 hwz i.val)
    (fun i ↦ by
      rw [op_mul, mul_smul, show op Y' • op (Y' ^ i.val) • w = op (Y' ^ (i.val + 1)) • w by
        rw [← mul_smul, ← op_mul, ← pow_succ], qhInv_x_smul_qhY_pow hq0 hwx hwz]; simp) hsep
    (fun i ↦ by
      rw [qhInv_x_smul_qhY_pow hq0 hwx hwz i.val]; rcases hval : i.val with _ | m; · simp
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩))
    (fun i ↦ by
      rw [← mul_smul, ← op_mul, ← pow_succ]
      by_cases hlt : i.val + 1 < d; · exact Submodule.subset_span ⟨⟨i.val + 1, hlt⟩, rfl⟩
      · rw [show i.val + 1 = d by omega]; exact hlast)
    fun i ↦ by
      rw [qhZ_smul_qhY_pow hq0 hwz i.val]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma qhInv_zTorsionFree_beta_ne_zero [IsAlgClosed k] [FiniteDimensional k V]
    [IsSimpleModule H'ᵐᵒᵖ V] {n : ℕ} (hchar : 0 < ringChar k) (hn : 0 < n)
    (hq : IsPrimitiveRoot q n) (hztf : IsElemRightTorsionFree Z' V) {β : k} (hβ0 : β ≠ 0)
    (hx0 : ∀ v : V, op (X' ^ (n * ringChar k)) • v = 0)
    (hβ : ∀ v : V, op (Y' ^ (n * ringChar k)) • v = β • v) :
    Module.finrank k V = n * ringChar k := by
  have _ := IsSimpleModule.nontrivial H'ᵐᵒᵖ V; have hq0 := hq.ne_zero hn.ne'
  have hnp := Nat.mul_pos hn hchar
  obtain ⟨w, hw0, hwx, lam, hlam0, hwz⟩ := qhInv_ker_qhX_eigenvector hx0 hztf
  refine qhInv_finrank_of_qhY_pow hq0 hnp hwx hwz (fun j hj h0 ↦ hw0 <| by
      have h1 := congrArg (op (Y' ^ (n * ringChar k - j)) • ·) h0
      rw [smul_zero, ← mul_smul, ← op_mul, ← pow_add, Nat.add_sub_of_le hj.le, hβ] at h1
      exact (smul_eq_zero.mp h1).resolve_left hβ0)
    (by rw [hβ]; exact Submodule.smul_mem _ β (Submodule.subset_span ⟨⟨0, hnp⟩, by simp⟩))
    fun i j hz hyx ↦ by
      rw [mul_assoc, mul_assoc, hz] at hyx
      exact qhInv_sep_pow_natCast hchar hn hq (mul_right_cancel₀ hlam0 hz)
        (add_right_cancel (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero j.val hq0) hlam0) hyx))

private lemma qhInv_zTorsionFree_alpha_beta_zero [IsAlgClosed k] [FiniteDimensional k V]
    [IsSimpleModule H'ᵐᵒᵖ V] {n : ℕ} (hchar : 0 < ringChar k) (hn : 0 < n)
    (hq : IsPrimitiveRoot q n) (hztf : IsElemRightTorsionFree Z' V)
    (hx0 : ∀ v : V, op (X' ^ (n * ringChar k)) • v = 0)
    (hy0 : ∀ v : V, op (Y' ^ (n * ringChar k)) • v = 0) : Module.finrank k V = ringChar k := by
  classical
  have _ := IsSimpleModule.nontrivial H'ᵐᵒᵖ V; have hq0 := hq.ne_zero hn.ne'
  obtain ⟨w, hw0, hwx, lam, hlam0, hwz⟩ := qhInv_ker_qhX_eigenvector hx0 hztf
  have hex : ∃ m : ℕ, 0 < m ∧ op (Y' ^ m) • w = 0 := ⟨_, Nat.mul_pos hn hchar, hy0 w⟩
  let r := Nat.find hex; have hr_spec := Nat.find_spec hex
  have hr_ne (j : ℕ) (hj : j < r) : op (Y' ^ j) • w ≠ 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0; · simpa using hw0
    exact fun h0 ↦ Nat.find_min hex hj ⟨hj0, h0⟩
  have hrx : op X' • op (Y' ^ r) • w = 0 := by rw [hr_spec.2, smul_zero]
  rw [qhInv_x_smul_qhY_pow hq0 hwx hwz r, smul_eq_zero] at hrx
  have hr_cast0 : (r : k) = 0 := (mul_eq_zero.mp (mul_eq_zero.mp (hrx.resolve_right
    (hr_ne (r - 1) (Nat.sub_lt hr_spec.1 Nat.one_pos))) |>.resolve_right hlam0)).resolve_right
      (pow_ne_zero _ hq0)
  have hpr_le : ringChar k ≤ r := Nat.le_of_dvd hr_spec.1 ((ringChar.spec k r).mp hr_cast0)
  have hr_eq : r = ringChar k := by
    by_contra hne_p
    let vt : ℕ → V := fun i ↦ op (Y' ^ (ringChar k + i)) • w
    let W := qhSpanSubmodule vt (fun i ↦ by
        dsimp only [vt]; rw [qhInv_x_smul_qhY_pow hq0 hwx hwz (ringChar k + i)]
        rcases i with _ | m; · simp
        rw [show ringChar k + (m + 1) - 1 = ringChar k + m by omega]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))
      (fun i ↦ by dsimp only [vt]; rw [← mul_smul, ← op_mul, ← pow_succ, add_assoc]
                  exact Submodule.subset_span ⟨i + 1, rfl⟩)
      (fun i ↦ by dsimp only [vt]; rw [qhZ_smul_qhY_pow hq0 hwz]
                  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hW : W ≠ ⊥ := fun hb ↦ hr_ne (ringChar k) (lt_of_le_of_ne hpr_le (Ne.symm hne_p)) <| by
      have hm : vt 0 ∈ W := Submodule.subset_span ⟨0, rfl⟩; rwa [hb] at hm
    exact hr_ne (r - ringChar k) (Nat.sub_lt hr_spec.1 hchar) <| Submodule.span_induction
      (fun _ ⟨i, hi⟩ ↦ by rw [← hi]; dsimp only [vt]; rw [← mul_smul, ← op_mul, ← pow_add,
        show ringChar k + i + (r - ringChar k) = r + i by omega, pow_add, op_mul, mul_smul,
        hr_spec.2, smul_zero])
      (smul_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add, h₁, h₂, add_zero])
      (fun c _ _ h ↦ by rw [qh_op_smul_smul, h, smul_zero])
      ((eq_bot_or_eq_top W).resolve_left hW ▸ Submodule.mem_top : w ∈ W)
  refine qhInv_finrank_of_qhY_pow hq0 hchar hwx hwz (fun j hj ↦ hr_ne j (hr_eq ▸ hj))
    (by rw [← hr_eq, hr_spec.2]; exact Submodule.zero_mem _) fun i j hz hyx ↦ by
      rw [mul_assoc, mul_assoc, hz] at hyx
      exact qhInv_fin_char_inj hchar (add_right_cancel
        (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero j.val hq0) hlam0) hyx))

end InvHelpers

/-- In positive char $\mathfrak{p}$, any simple $z$-torsionfree right $\mathcal{H}'_q$-module has
dimension $n\mathfrak{p}$ ($x$- or $y$-torsionfree) or $\mathfrak{p}$ ($x, y$-torsion). -/
theorem qhInv_zTorsionFree_isSimpleModule_finrank {k : Type*} [Field k] [IsAlgClosed k] {q : k}
    (hchar : 0 < ringChar k) {n : ℕ} (hn : 0 < n) (hq : IsPrimitiveRoot q n) {V : Type*}
    [AddCommGroup V] [Module k V] [Module (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V]
    (hztf : IsElemRightTorsionFree (qhZ k q⁻¹ q) V) :
    (IsElemRightTorsionFree (qhX k q⁻¹ q) V ∨ IsElemRightTorsionFree (qhY k q⁻¹ q) V →
      Module.finrank k V = n * ringChar k) ∧
    (IsElemRightTorsion (qhX k q⁻¹ q) V ∧ IsElemRightTorsion (qhY k q⁻¹ q) V →
      Module.finrank k V = ringChar k) ∧
    (Module.finrank k V = n * ringChar k ∨ Module.finrank k V = ringChar k) := by
  have hq0 := hq.ne_zero hn.ne'; have hnp := Nat.mul_pos hn hchar
  let _ := qh_isPrimeRing (inv_ne_zero hq0) hq0
  have _ : Algebra.IsPI k (QuantumHeisenberg k q⁻¹ q) := qhInv_isPI_of_posChar hchar hn hq
  have _ : FiniteDimensional k V :=
    (IsSimpleModule.finrank_le_piDegree_mulOpposite_of_isPrimeRing_of_finiteType k
      (A := QuantumHeisenberg k q⁻¹ q) (V := V)).1
  have _ := IsSimpleModule.nontrivial (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V
  obtain ⟨α, hα⟩ := qhInv_center_act_scalar (V := V) (qhInv_x_pow_mem_center hq.pow_eq_one)
  obtain ⟨β, hβ⟩ := qhInv_center_act_scalar (V := V) (qhInv_y_pow_mem_center hq0 hq.pow_eq_one)
  have hnot_t {a : QuantumHeisenberg k q⁻¹ q} {c : k} (hc : c ≠ 0)
      (hp : ∀ v : V, op (a ^ (n * ringChar k)) • v = c • v) : ¬ IsElemRightTorsion a V := fun ht ↦
    let ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    hv₀ (isElemRightTorsionFree_iff.mp (isElemRightTorsionFree_of_injective (M := V) (a := a)
      fun u v huv ↦ smul_right_injective V hc <| by
        have ho (x : V) : op (a ^ (n * ringChar k - 1)) • op a • x = c • x := by
          rw [← mul_smul, ← op_mul, ← pow_succ', Nat.sub_add_cancel hnp, hp x]
        change op a • u = op a • v at huv; dsimp only; rw [← ho u, huv, ho v]) v₀
      (isElemRightTorsion_iff.mp ht v₀))
  have hnot_tf {a : QuantumHeisenberg k q⁻¹ q} (h0 : ∀ v : V, op (a ^ (n * ringChar k)) • v = 0) :
      ¬ IsElemRightTorsionFree a V := fun htf ↦
    let ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    hv₀ (isElemRightTorsionFree_iff.mp htf v₀ ⟨n * ringChar k, h0 v₀⟩)
  by_cases hα0 : α = 0
  · have hx0 : ∀ v : V, op (qhX k q⁻¹ q ^ (n * ringChar k)) • v = 0 :=
      fun v ↦ by rw [hα, hα0, zero_smul]
    by_cases hβ0 : β = 0
    · have hy0 : ∀ v : V, op (qhY k q⁻¹ q ^ (n * ringChar k)) • v = 0 :=
        fun v ↦ by rw [hβ, hβ0, zero_smul]
      have hd := qhInv_zTorsionFree_alpha_beta_zero hchar hn hq hztf hx0 hy0
      exact ⟨fun h ↦ absurd h (not_or.mpr ⟨hnot_tf hx0, hnot_tf hy0⟩), fun _ ↦ hd, Or.inr hd⟩
    · have hd := qhInv_zTorsionFree_beta_ne_zero hchar hn hq hztf hβ0 hx0 hβ
      exact ⟨fun _ ↦ hd, fun ht ↦ absurd ht.2 (hnot_t hβ0 hβ), Or.inl hd⟩
  · have hd := qhInv_zTorsionFree_alpha_ne_zero hchar hn hq hztf hα0 hα
    exact ⟨fun _ ↦ hd, fun ht ↦ absurd ht.1 (hnot_t hα0 hα), Or.inl hd⟩

/-! #### Explicit simple modules `qhInvV1` (dim `n * p`) and `qhInvV3` (dim `p`) -/

/-- Explicit $(n\mathfrak{p})$-dim simple $z$-torsionfree right $\mathcal{H}'_q$-module. -/
@[ext] structure qhInvV1 {k : Type*} [Field k] (q : k) {n : ℕ}
    (hchar : 0 < ringChar k) (hn : 0 < n) (hq : IsPrimitiveRoot q n) : Type _ where
  /-- Coordinate vector on `Fin (n * ringChar k)`. -/
  toFun : Fin (n * ringChar k) → k
section InvV1
variable {k : Type*} [Field k] {q : k} {n : ℕ} {hchar : 0 < ringChar k}
  {hn : 0 < n} {hq : IsPrimitiveRoot q n}
/-- Additive commutative group structure on `qhInvV1`. -/
instance instAddCommGroupQhInvV1 : AddCommGroup (qhInvV1 q hchar hn hq) :=
  Equiv.addCommGroup ⟨qhInvV1.toFun, qhInvV1.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- $k$-vector space structure on `qhInvV1`. -/
instance instModuleBaseQhInvV1 : Module k (qhInvV1 q hchar hn hq) :=
  AddEquiv.module k (Equiv.addEquiv ⟨qhInvV1.toFun, qhInvV1.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)
/-- Coordinate $k$-linear equivalence `qhInvV1 ≃ₗ[k] (Fin (n * ringChar k) → k)`. -/
@[expose] def qhInvV1.equivFun (q : k) (hchar : 0 < ringChar k) (hn : 0 < n)
    (hq : IsPrimitiveRoot q n) : qhInvV1 q hchar hn hq ≃ₗ[k] (Fin (n * ringChar k) → k) :=
  { toFun := qhInvV1.toFun, invFun := qhInvV1.mk, left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- `FiniteDimensional k (qhInvV1 ...)`. -/
instance instFiniteDimensionalQhInvV1 : FiniteDimensional k (qhInvV1 q hchar hn hq) :=
  (qhInvV1.equivFun q hchar hn hq).symm.finiteDimensional
/-- Dimension $\dim_k \mathcal{V}'_1 = n \cdot \mathrm{char}(k)$. -/
theorem qhInvV1_finrank (q : k) (hchar : 0 < ringChar k) (hn : 0 < n) (hq : IsPrimitiveRoot q n) :
    Module.finrank k (qhInvV1 q hchar hn hq) = n * ringChar k := by
  rw [(qhInvV1.equivFun q hchar hn hq).finrank_eq, Module.finrank_fin_fun]
/-- Universal right-action algebra homomorphism for `qhInvV1`. -/
def qhInvV1.actHom (q : k) (hchar : 0 < ringChar k) (hn : 0 < n) (hq : IsPrimitiveRoot q n) :
    (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ →ₐ[k] Module.End k (qhInvV1 q hchar hn hq) :=
  let hd := Nat.mul_pos hn hchar; let e := qhInvV1.equivFun q hchar hn hq
  have hqn : q ^ (n * ringChar k) = 1 := by rw [pow_mul, hq.pow_eq_one, one_pow]
  qhRightActionAlgHom (qhNextEnd hd e fun _ ↦ 1)
    (qhPrevEnd hd e fun i ↦ -(i.val : k) * (q⁻¹) ^ i.val) (qhDiagEnd e fun i ↦ (q⁻¹) ^ i.val)
    (qhNextEnd_comp_qhDiagEnd hd _ _ _ _ fun i ↦ by
      rw [inv_inv, qhFinNext_val, inv_pow_mod_eq_of_pow_eq_one hqn, pow_succ']
      field_simp [hq.ne_zero hn.ne'])
    (qhPrevEnd_comp_qhDiagEnd hd _ _ _ _ fun i ↦ by
      have h2 := inv_pow_mod_eq_of_pow_eq_one hqn ((qhFinPrev hd i).val + 1)
      change (q⁻¹) ^ (qhFinNext hd (qhFinPrev hd i)).val = _ at h2
      rw [qhFinNext_qhFinPrev, pow_succ'] at h2
      change _ * (q⁻¹) ^ i.val = q⁻¹ * ((q⁻¹) ^ (qhFinPrev hd i).val * _)
      rw [← mul_assoc q⁻¹, ← h2]; ring)
    (qhNextEnd_comm_qhPrevEnd hd _ _ _ _ _ fun i ↦ by
      have hm : ((qhFinNext hd i).val : k) = (i.val : k) + 1 := by
        have h := congrArg (Nat.cast (R := k)) (Nat.div_add_mod (i.val + 1) (n * ringChar k))
        push_cast at h; simpa [← qhFinNext_val hd i, ringChar.Nat.cast_ringChar] using h
      change -(i.val : k) * (q⁻¹) ^ i.val * 1 -
        q * (1 * (-((qhFinNext hd i).val : k) * (q⁻¹) ^ (qhFinNext hd i).val)) = (q⁻¹) ^ i.val
      rw [hm, qhFinNext_val, inv_pow_mod_eq_of_pow_eq_one hqn, pow_succ']
      field_simp [hq.ne_zero hn.ne']; ring)
/-- Right $\mathcal{H}'_q$-module structure on `qhInvV1`. -/
@[instance_reducible] instance instModuleQhInvV1 :
    Module (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvV1 q hchar hn hq) :=
  Module.compHom _ (qhInvV1.actHom q hchar hn hq).toRingHom
/-- Scalar tower compatibility for `qhInvV1`. -/
instance instIsScalarTowerQhInvV1 :
    IsScalarTower k (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvV1 q hchar hn hq) :=
  qhInv_tower_of_actHom (qhInvV1.actHom q hchar hn hq)
private lemma qhInvV1_op_qhZ (i : Fin (n * ringChar k)) :
    op (qhZ k q⁻¹ q) • (qhInvV1.equivFun q hchar hn hq).symm (Pi.single i 1) =
      (q⁻¹) ^ i.val • (qhInvV1.equivFun q hchar hn hq).symm (Pi.single i 1) := by
  change (qhInvV1.actHom q hchar hn hq (op (qhZ k q⁻¹ q))) _ = _
  dsimp [qhInvV1.actHom]; rw [qhRightActionAlgHom_op_qhZ]; exact qhDiagEnd_vec _ _ i
/-- `qhInvV1` is a simple right $\mathcal{H}'_q$-module. -/
theorem qhInvV1_isSimpleModule (q : k) (hchar : 0 < ringChar k) (hn : 0 < n)
    (hq : IsPrimitiveRoot q n) :
    IsSimpleModule (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvV1 q hchar hn hq) := by
  have hd := Nat.mul_pos hn hchar; let e := qhInvV1.equivFun q hchar hn hq
  have hx (i : Fin (n * ringChar k)) : op (qhX k q⁻¹ q) • e.symm (Pi.single i 1) =
      e.symm (Pi.single (qhFinNext hd i) 1) := by
    change (qhInvV1.actHom q hchar hn hq (op (qhX k q⁻¹ q))) _ = _
    dsimp [qhInvV1.actHom]; rw [qhRightActionAlgHom_op_qhX]
    exact (qhNextEnd_vec hd e _ i).trans (one_smul _ _)
  refine qhInv_isSimpleModule_of_two_diag hd e (qhZ k q⁻¹ q) (qhY k q⁻¹ q * qhX k q⁻¹ q)
    (fun i ↦ (q⁻¹) ^ i.val) (fun i ↦ -(i.val : k) * (q⁻¹) ^ i.val) qhInvV1_op_qhZ (fun i ↦ by
      rw [op_mul, mul_smul]; change (qhInvV1.actHom q hchar hn hq (op (qhX k q⁻¹ q)))
        ((qhInvV1.actHom q hchar hn hq (op (qhY k q⁻¹ q))) _) = _
      dsimp [qhInvV1.actHom]; rw [qhRightActionAlgHom_op_qhX, qhRightActionAlgHom_op_qhY,
        qhPrevEnd_vec hd e _ i, map_smul, qhNextEnd_vec hd e _ _, qhFinNext_qhFinPrev, one_smul])
    (fun i j h1 h2 ↦ qhInv_sep_pow_natCast hchar hn hq
      (by simpa [inv_pow] using congrArg Inv.inv h1)
      (neg_injective (mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero (hq.ne_zero hn.ne')))
        (h1 ▸ h2))))
    fun W i hiW j ↦ by
      obtain ⟨t, rfl⟩ := exists_iterate_qhFinNext hd i j
      exact Nat.rec hiW (fun _ iht ↦ (Function.iterate_succ_apply' ..) ▸ hx _ ▸
        W.smul_mem _ iht) t
/-- `qhInvV1` is $z$-torsionfree. -/
theorem qhInvV1_z_torsionFree (q : k) (hchar : 0 < ringChar k) (hn : 0 < n)
    (hq : IsPrimitiveRoot q n) : IsElemRightTorsionFree (qhZ k q⁻¹ q) (qhInvV1 q hchar hn hq) :=
  qhFin_diag_torsionFree (qhInvV1.equivFun q hchar hn hq) (fun i ↦ (q⁻¹) ^ i.val)
    (fun _ ↦ pow_ne_zero _ (inv_ne_zero (hq.ne_zero hn.ne'))) qhInvV1_op_qhZ
end InvV1

/-- Explicit $\mathrm{char}(k)$-dim simple $z$-torsionfree right $\mathcal{H}'_q$-module. -/
@[ext] structure qhInvV3 {k : Type*} [Field k] (q : k) (hq0 : q ≠ 0)
    (hchar : 0 < ringChar k) : Type _ where
  /-- Coordinate vector on `Fin (ringChar k)`. -/
  toFun : Fin (ringChar k) → k
section InvV3
variable {k : Type*} [Field k] {q : k} {hq0 : q ≠ 0} {hchar : 0 < ringChar k}
/-- Additive commutative group structure on `qhInvV3`. -/
instance instAddCommGroupQhInvV3 : AddCommGroup (qhInvV3 q hq0 hchar) :=
  Equiv.addCommGroup ⟨qhInvV3.toFun, qhInvV3.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- $k$-vector space structure on `qhInvV3`. -/
instance instModuleBaseQhInvV3 : Module k (qhInvV3 q hq0 hchar) :=
  AddEquiv.module k (Equiv.addEquiv ⟨qhInvV3.toFun, qhInvV3.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)
/-- Coordinate $k$-linear equivalence `qhInvV3 ≃ₗ[k] (Fin (ringChar k) → k)`. -/
@[expose] def qhInvV3.equivFun (q : k) (hq0 : q ≠ 0) (hchar : 0 < ringChar k) :
    qhInvV3 q hq0 hchar ≃ₗ[k] (Fin (ringChar k) → k) :=
  { toFun := qhInvV3.toFun, invFun := qhInvV3.mk, left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- `FiniteDimensional k (qhInvV3 ...)`. -/
instance instFiniteDimensionalQhInvV3 : FiniteDimensional k (qhInvV3 q hq0 hchar) :=
  (qhInvV3.equivFun q hq0 hchar).symm.finiteDimensional
/-- Dimension $\dim_k \mathcal{V}'_3 = \mathrm{char}(k)$. -/
theorem qhInvV3_finrank (q : k) (hq0 : q ≠ 0) (hchar : 0 < ringChar k) :
    Module.finrank k (qhInvV3 q hq0 hchar) = ringChar k := by
  rw [(qhInvV3.equivFun q hq0 hchar).finrank_eq, Module.finrank_fin_fun]
/-- Universal right-action algebra homomorphism for `qhInvV3`. -/
def qhInvV3.actHom (q : k) (hq0 : q ≠ 0) (hchar : 0 < ringChar k) :
    (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ →ₐ[k] Module.End k (qhInvV3 q hq0 hchar) :=
  let e := qhInvV3.equivFun q hq0 hchar
  qhRightActionAlgHom (qhPrevEnd hchar e fun i ↦ (i.val : k) * q ^ (i.val - 1))
    (qhNextEnd hchar e fun i ↦ if i.val + 1 < ringChar k then (1 : k) else 0)
    (qhDiagEnd e fun i ↦ q ^ i.val)
    (qhPrevEnd_comp_qhDiagEnd hchar _ _ _ _ fun i ↦ by
      rw [inv_inv]; rcases Nat.eq_zero_or_pos i.val with h0 | hp; · simp [h0]
      rw [qhFinPrev_val_pos hchar hp]
      have hp1 : q * q ^ (i.val - 1) = q ^ i.val := by rw [← pow_succ', Nat.sub_add_cancel hp]
      change _ * q ^ i.val = q * (q ^ (i.val - 1) * _); rw [← hp1]; ring)
    (qhNextEnd_comp_qhDiagEnd hchar _ _ _ _ fun i ↦ by
      by_cases h : i.val + 1 < ringChar k
      · simp only [h, ↓reduceIte, one_mul, mul_one, qhFinNext_val_lt hchar h, pow_succ']
        field_simp [hq0]
      · simp [h])
    (qhPrevEnd_comm_qhNextEnd hchar _ _ _ _ _ fun i ↦ by
      have _ : NeZero (ringChar k) := ⟨hchar.ne'⟩; have _ : CharP k (ringChar k) := ringChar.charP k
      have h1 : 1 < ringChar k := (CharP.char_is_prime_of_pos k (ringChar k)).out.two_le
      rcases Nat.eq_zero_or_pos i.val with h0 | hp
      · simp [h0, h1, qhFinNext_val_lt hchar (show i.val + 1 < ringChar k by omega)]
      have hp' : (qhFinPrev hchar i).val + 1 < ringChar k := by
        rw [qhFinPrev_val_pos hchar hp]; have := i.isLt; omega
      have hp1 : q * q ^ (i.val - 1) = q ^ i.val := by rw [← pow_succ', Nat.sub_add_cancel hp]
      by_cases h : i.val + 1 < ringChar k
      · simp only [h, ↓reduceIte, qhFinNext_val_lt hchar h, hp', one_mul, mul_one,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [mul_left_comm q (i.val : k), hp1]; ring
      have hc : (i.val : k) + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, show i.val + 1 = ringChar k by have := i.isLt; omega,
          ringChar.Nat.cast_ringChar]
      simp only [h, ↓reduceIte, zero_mul, hp', mul_one, zero_sub]
      rw [mul_left_comm q (i.val : k), hp1, ← neg_mul, neg_eq_iff_add_eq_zero.mpr hc, one_mul])
/-- Right $\mathcal{H}'_q$-module structure on `qhInvV3`. -/
@[instance_reducible] instance instModuleQhInvV3 :
    Module (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvV3 q hq0 hchar) :=
  Module.compHom _ (qhInvV3.actHom q hq0 hchar).toRingHom
/-- Scalar tower compatibility for `qhInvV3`. -/
instance instIsScalarTowerQhInvV3 :
    IsScalarTower k (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvV3 q hq0 hchar) :=
  qhInv_tower_of_actHom (qhInvV3.actHom q hq0 hchar)
private lemma qhInvV3_op_qhZ (i : Fin (ringChar k)) :
    op (qhZ k q⁻¹ q) • (qhInvV3.equivFun q hq0 hchar).symm (Pi.single i 1) =
      q ^ i.val • (qhInvV3.equivFun q hq0 hchar).symm (Pi.single i 1) := by
  change (qhInvV3.actHom q hq0 hchar (op (qhZ k q⁻¹ q))) _ = _
  dsimp [qhInvV3.actHom]; rw [qhRightActionAlgHom_op_qhZ]; exact qhDiagEnd_vec _ _ i
/-- `qhInvV3` is a simple right $\mathcal{H}'_q$-module. -/
theorem qhInvV3_isSimpleModule (q : k) (hq0 : q ≠ 0) (hchar : 0 < ringChar k) :
    IsSimpleModule (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvV3 q hq0 hchar) := by
  let e := qhInvV3.equivFun q hq0 hchar
  have hx (i : Fin (ringChar k)) : op (qhX k q⁻¹ q) • e.symm (Pi.single i 1) =
      ((i.val : k) * q ^ (i.val - 1)) • e.symm (Pi.single (qhFinPrev hchar i) 1) := by
    change (qhInvV3.actHom q hq0 hchar (op (qhX k q⁻¹ q))) _ = _
    dsimp [qhInvV3.actHom]; rw [qhRightActionAlgHom_op_qhX]; exact qhPrevEnd_vec hchar e _ i
  have hy (i : Fin (ringChar k)) : op (qhY k q⁻¹ q) • e.symm (Pi.single i 1) =
      (if i.val + 1 < ringChar k then (1 : k) else 0) •
        e.symm (Pi.single (qhFinNext hchar i) 1) := by
    change (qhInvV3.actHom q hq0 hchar (op (qhY k q⁻¹ q))) _ = _
    dsimp [qhInvV3.actHom]; rw [qhRightActionAlgHom_op_qhY]; exact qhNextEnd_vec hchar e _ i
  refine qhInv_isSimpleModule_of_two_diag hchar e (qhZ k q⁻¹ q) (qhY k q⁻¹ q * qhX k q⁻¹ q)
    (fun i ↦ q ^ i.val) (fun i ↦ ((i.val + 1 : ℕ) : k) * q ^ i.val) qhInvV3_op_qhZ (fun i ↦ by
      rw [op_mul, mul_smul, hy, qh_op_smul_smul, hx]; by_cases hlt : i.val + 1 < ringChar k
      · simp [hlt, qhFinNext_val_lt hchar hlt]
      · simp [show i.val + 1 = ringChar k by have := i.isLt; omega]) (fun i j h1 h2 ↦ by
      have hk := mul_right_cancel₀ (pow_ne_zero j.val hq0) (h1 ▸ h2)
      push_cast at hk; exact qhInv_fin_char_inj hchar (add_right_cancel hk)) fun W i hiW j ↦ by
      have hdown : ∀ m (hm : m < ringChar k), e.symm (Pi.single ⟨m, hm⟩ 1) ∈ W →
          e.symm (Pi.single ⟨0, hchar⟩ 1) ∈ W := fun m ↦ Nat.rec (fun _ h ↦ h) (fun m ih hm hmW ↦
        by
        have h0 : (((m + 1 : ℕ) : k) * q ^ m) ≠ 0 := mul_ne_zero (fun h ↦ absurd (Nat.le_of_dvd
          (Nat.succ_pos m) ((ringChar.spec k (m + 1)).mp h)) (by omega)) (pow_ne_zero m hq0)
        have hsm := W.smul_mem (algebraMap k _ (((m + 1 : ℕ) : k) * q ^ m)⁻¹)
          (W.smul_mem (op (qhX k q⁻¹ q)) hmW)
        rw [algebraMap_smul, hx ⟨m + 1, hm⟩, Nat.add_sub_cancel, show qhFinPrev hchar ⟨m + 1, hm⟩ =
          ⟨m, by omega⟩ from Fin.ext (qhFinPrev_val_pos hchar (Nat.succ_pos m)), smul_smul,
          inv_mul_cancel₀ h0, one_smul] at hsm; exact ih (by omega) hsm) m
      have hall : ∀ m (hm : m < ringChar k), e.symm (Pi.single ⟨m, hm⟩ 1) ∈ W := fun m ↦ Nat.rec
        (fun _ ↦ hdown i.val i.isLt hiW) (fun m ih hm ↦ by
          simpa only [hy ⟨m, by omega⟩, hm, ↓reduceIte, one_smul, show qhFinNext hchar
            ⟨m, by omega⟩ = ⟨m + 1, hm⟩ from Fin.ext (qhFinNext_val_lt hchar hm)] using
            W.smul_mem (op (qhY k q⁻¹ q)) (ih (by omega))) m
      exact hall j.val j.isLt
/-- `qhInvV3` is $z$-torsionfree. -/
theorem qhInvV3_z_torsionFree (q : k) (hq0 : q ≠ 0) (hchar : 0 < ringChar k) :
    IsElemRightTorsionFree (qhZ k q⁻¹ q) (qhInvV3 q hq0 hchar) :=
  qhFin_diag_torsionFree (qhInvV3.equivFun q hq0 hchar) (fun i ↦ q ^ i.val)
    (fun _ ↦ pow_ne_zero _ hq0) qhInvV3_op_qhZ
end InvV3

section BaseChange
open Algebra.TensorProduct (tmul_mul_tmul)
open TensorProduct (smul_tmul smul_tmul' tmul_sub)
private def qhInvBaseChangeAlgEquiv (k L : Type*) [Field k] [Field L] [Algebra k L] (p q : k) :
    L ⊗[k] QuantumHeisenberg k p q ≃ₐ[L]
      QuantumHeisenberg L (algebraMap k L p) (algebraMap k L q) :=
  let pL := algebraMap k L p; let qL := algebraMap k L q
  let _ : Algebra k (QuantumHeisenberg L pL qL) :=
    { smul := fun r a ↦ algebraMap k L r • a
      algebraMap := (algebraMap L _).comp (algebraMap k L)
      commutes' := fun r a ↦ Algebra.commutes (algebraMap k L r) a
      smul_def' := fun r a ↦ Algebra.smul_def (algebraMap k L r) a }
  have _ : IsScalarTower k L (QuantumHeisenberg L pL qL) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let toQH : QuantumHeisenberg k p q →ₐ[k] QuantumHeisenberg L pL qL := qhLiftAlgHom (qhX L pL qL)
    (qhY L pL qL) (qhZ L pL qL) (qhZ_mul_qhX.trans (by rw [← map_inv₀ (algebraMap k L) p]; rfl))
    qhZ_mul_qhY qhY_mul_qhX_sub
  let fwd := Algebra.TensorProduct.lift (Algebra.ofId L _) toQH fun r u ↦
    show Commute ((Algebra.ofId L _) r) (toQH u) from Algebra.commutes r _
  let bwd : QuantumHeisenberg L pL qL →ₐ[L] L ⊗[k] QuantumHeisenberg k p q :=
    qhLiftAlgHom (1 ⊗ₜ[k] qhX k p q) (1 ⊗ₜ[k] qhY k p q) (1 ⊗ₜ[k] qhZ k p q)
      (by rw [tmul_mul_tmul, one_mul, qhZ_mul_qhX, ← smul_tmul, Algebra.smul_def, mul_one,
        tmul_mul_tmul, one_mul, smul_tmul', smul_eq_mul, mul_one, ← map_inv₀ (algebraMap k L) p])
      (by rw [tmul_mul_tmul, one_mul, qhZ_mul_qhY, ← smul_tmul, Algebra.smul_def, mul_one,
        tmul_mul_tmul, one_mul, smul_tmul', smul_eq_mul, mul_one])
      (by rw [tmul_mul_tmul, one_mul, tmul_mul_tmul, one_mul, smul_tmul', smul_eq_mul, mul_one]
          dsimp only [qL]; rw [← mul_one (algebraMap k L q), ← Algebra.smul_def, smul_tmul,
            ← tmul_sub, qhY_mul_qhX_sub])
  have hf (u : QuantumHeisenberg k p q) : fwd (1 ⊗ₜ[k] u) = toQH u :=
    (Algebra.TensorProduct.lift_tmul _ _ _ 1 u).trans (by rw [map_one, one_mul])
  AlgEquiv.ofAlgHom fwd bwd
    (qhAlgHom_ext (by change fwd (bwd _) = _; rw [qhLiftAlgHom_qhX, hf, qhLiftAlgHom_qhX]; rfl)
      (by change fwd (bwd _) = _; rw [qhLiftAlgHom_qhY, hf, qhLiftAlgHom_qhY]; rfl)
      (by change fwd (bwd _) = _; rw [qhLiftAlgHom_qhZ, hf, qhLiftAlgHom_qhZ]; rfl))
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (qhAlgHom_ext
      (by change bwd (fwd (1 ⊗ₜ[k] _)) = 1 ⊗ₜ[k] _
          rw [hf, qhLiftAlgHom_qhX, qhLiftAlgHom_qhX])
      (by change bwd (fwd (1 ⊗ₜ[k] _)) = 1 ⊗ₜ[k] _
          rw [hf, qhLiftAlgHom_qhY, qhLiftAlgHom_qhY])
      (by change bwd (fwd (1 ⊗ₜ[k] _)) = 1 ⊗ₜ[k] _
          rw [hf, qhLiftAlgHom_qhZ, qhLiftAlgHom_qhZ])))
end BaseChange

/-- Exact PI degree in positive char: $\mathrm{PI\text{-}deg}(\mathcal{H}'_q) = n\mathfrak{p}$. -/
theorem qhInv_piDegree_eq_of_posChar {k : Type*} [Field k] {q : k} {n : ℕ}
    (hchar : 0 < ringChar k) (hn : 0 < n) (hq : IsPrimitiveRoot q n) :
    Algebra.piDegree (QuantumHeisenberg k q⁻¹ q) = n * ringChar k := by
  have hq0 := hq.ne_zero hn.ne'; let L := AlgebraicClosure k; let qL := algebraMap k L q
  let _ := qh_isPrimeRing (inv_ne_zero hq0) hq0
  have _ : Algebra.IsPI k (QuantumHeisenberg k q⁻¹ q) := qhInv_isPI_of_posChar hchar hn hq
  have _ : Algebra.IsPI ℤ (QuantumHeisenberg k q⁻¹ q) :=
    (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  have hqL := hq.map_of_injective (algebraMap k L).injective; have hqL0 := hqL.ne_zero hn.ne'
  have hce : ringChar L = ringChar k := (Algebra.ringChar_eq k L).symm
  have hcL : 0 < ringChar L := hce ▸ hchar
  let _ := qh_isPrimeRing (inv_ne_zero hqL0) hqL0
  have _ : Algebra.IsPI L (QuantumHeisenberg L qL⁻¹ qL) := qhInv_isPI_of_posChar hcL hn hqL
  have hpi_eq : Algebra.piDegree (QuantumHeisenberg L qL⁻¹ qL) =
      Algebra.piDegree (QuantumHeisenberg k q⁻¹ q) := by
    have he := (qhInvBaseChangeAlgEquiv k L q⁻¹ q).toRingEquiv.piDegree_eq
    rw [map_inv₀] at he; rw [← he, IsPrimeRing.piDegree_baseChange k L]
  have hge : n * ringChar k ≤ Algebra.piDegree (QuantumHeisenberg L qL⁻¹ qL) := by
    let _ := qhInvV1_isSimpleModule qL hcL hn hqL
    have hfin := IsSimpleModule.finrank_le_piDegree_mulOpposite_of_isPrimeRing_of_finiteType L
      (A := QuantumHeisenberg L qL⁻¹ qL) (V := qhInvV1 qL hcL hn hqL)
    rw [qhInvV1_finrank, hce] at hfin; exact hfin.2.2.1
  have hle : Algebra.piDegree (QuantumHeisenberg L qL⁻¹ qL) ≤ n * ringChar k := by
    obtain ⟨V, _, _, _, _, _, hsimp, hdim⟩ :=
      IsPrimeRing.exists_isSimpleRightModule_finrank_eq_piDegree L
        (A := QuantumHeisenberg L qL⁻¹ qL)
    rw [← hdim]
    rcases @isSimpleModule_normal_dichotomy (QuantumHeisenberg L qL⁻¹ qL) _ V _ _ hsimp _
        (isNormalElement_qhZ (inv_ne_zero hqL0)) with ⟨hzt, _⟩ | ⟨hztf, _⟩
    · rcases (qhInv_zTorsion_isSimpleModule_finrank hqL0 hn hqL hzt).2.2 with h1 | hn'
      exacts [h1 ▸ Nat.mul_pos hn hchar, hn' ▸ Nat.le_mul_of_pos_right n hchar]
    · rcases (qhInv_zTorsionFree_isSimpleModule_finrank hcL hn hqL hztf).2.2 with hnp | hp
      exacts [hce ▸ hnp.le, (hce ▸ hp) ▸ Nat.le_mul_of_pos_left (ringChar k) hn]
  exact hpi_eq ▸ le_antisymm hle hge

/-! ### 3. Case 2: Characteristic zero, polynomial module, Erratum #3, and Proposition 9.1 -/

/-- Simple right $\mathcal{H}'_q$-module $\mathbb{k}[t]$ in characteristic zero. -/
@[ext] structure qhInvPolyMod (k : Type*) [Field k] (q lam : k) : Type _ where
  /-- Underlying polynomial in $k[t]$. -/
  toPoly : Polynomial k
/-- Additive commutative group structure on `qhInvPolyMod`. -/
instance instAddCommGroupQhInvPolyMod {k : Type*} [Field k] {q lam : k} :
    AddCommGroup (qhInvPolyMod k q lam) :=
  Equiv.addCommGroup ⟨qhInvPolyMod.toPoly, qhInvPolyMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- $k$-vector space structure on `qhInvPolyMod`. -/
instance instModuleBaseQhInvPolyMod {k : Type*} [Field k] {q lam : k} :
    Module k (qhInvPolyMod k q lam) :=
  AddEquiv.module k
    (Equiv.addEquiv ⟨qhInvPolyMod.toPoly, qhInvPolyMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)
/-- Coordinate $k$-linear equivalence `qhInvPolyMod k q lam ≃ₗ[k] Polynomial k`. -/
@[expose] def qhInvPolyMod.equivPoly (k : Type*) [Field k] (q lam : k) :
    qhInvPolyMod k q lam ≃ₗ[k] Polynomial k :=
  { toFun := qhInvPolyMod.toPoly, invFun := qhInvPolyMod.mk, left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private def qhInvPolyMod.basis (k : Type*) [Field k] (q lam : k) :
    Module.Basis ℕ k (qhInvPolyMod k q lam) :=
  (Polynomial.basisMonomials k).map (qhInvPolyMod.equivPoly k q lam).symm
/-- Universal right-action algebra homomorphism for `qhInvPolyMod k q lam`. -/
def qhInvPolyMod.actHom {k : Type*} [Field k] {q : k} (hq0 : q ≠ 0) (lam : k) :
    (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ →ₐ[k] Module.End k (qhInvPolyMod k q lam) :=
  let b := qhInvPolyMod.basis k q lam
  let eX := b.constr k fun r ↦ if r = 0 then 0 else ((r : k) * q ^ (r - 1) * lam) • b (r - 1)
  qhRightActionAlgHom eX (b.constr k fun r ↦ b (r + 1)) (b.constr k fun r ↦ (lam * q ^ r) • b r)
    (b.ext fun r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, eX, Module.Basis.constr_basis,
        map_smul, inv_inv]; rcases r with _ | m; · simp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        map_smul, Module.Basis.constr_basis, smul_smul]; congr 1; rw [pow_succ']; ring)
    (b.ext fun r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.constr_basis, map_smul,
        smul_smul]; congr 1; rw [pow_succ']; field_simp [hq0])
    (b.ext fun r ↦ by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, eX,
        Module.Basis.constr_basis]; rcases r with _ | m; · simp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        map_smul, Module.Basis.constr_basis, smul_smul, ← sub_smul]; congr 1; push_cast; ring)
/-- Right $\mathcal{H}'_q$-module structure on `qhInvPolyMod k q lam` for `q ≠ 0`. -/
@[instance_reducible] def qhInvPolyMod.instModule {k : Type*} [Field k] {q lam : k}
    (hq0 : q ≠ 0) : Module (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvPolyMod k q lam) :=
  Module.compHom _ (qhInvPolyMod.actHom hq0 lam).toRingHom
/-- Scalar tower compatibility for `qhInvPolyMod.instModule`. -/
theorem qhInvPolyMod.instIsScalarTower {k : Type*} [Field k] {q lam : k} (hq0 : q ≠ 0) :
    let _ := qhInvPolyMod.instModule (lam := lam) hq0
    IsScalarTower k (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvPolyMod k q lam) :=
  qhInv_tower_of_actHom (qhInvPolyMod.actHom hq0 lam)
private lemma qhInvPolyMod_rep {k : Type*} [Field k] (q lam : k) (u : qhInvPolyMod k q lam) :
    u = ∑ i ∈ (qhInvPolyMod.equivPoly k q lam u).support,
      (qhInvPolyMod.equivPoly k q lam u).coeff i • qhInvPolyMod.basis k q lam i :=
  (qhInvPolyMod.equivPoly k q lam).injective <| by
    rw [map_sum]; simp_rw [map_smul, qhInvPolyMod.basis, Module.Basis.map_apply,
      LinearEquiv.apply_symm_apply, Polynomial.coe_basisMonomials, Polynomial.smul_monomial,
      smul_eq_mul, mul_one]; exact Polynomial.as_sum_support _

/-- Simplicity of `qhInvPolyMod k q lam` in char zero for $q, \lambda \ne 0$. -/
theorem qhInvPolyMod_isSimpleModule {k : Type*} [Field k] [CharZero k] {q lam : k}
    (hq0 : q ≠ 0) (hlam : lam ≠ 0) :
    let _ := qhInvPolyMod.instModule (lam := lam) hq0
    IsSimpleModule (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvPolyMod k q lam) := by
  classical
  let _ := qhInvPolyMod.instModule (lam := lam) hq0
  let _ := qhInvPolyMod.instIsScalarTower (lam := lam) hq0
  let e := qhInvPolyMod.equivPoly k q lam; let b := qhInvPolyMod.basis k q lam
  have hb_eq (r : ℕ) : qhInvPolyMod.equivPoly k q lam (b r) = Polynomial.monomial r 1 := by
    simp [b, qhInvPolyMod.basis, Polynomial.coe_basisMonomials]
  have hnt : Nontrivial (Submodule (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ (qhInvPolyMod k q lam)) :=
    ⟨⟨⊥, ⊤, fun h ↦ b.ne_zero 0 ((Submodule.mem_bot _).mp (h ▸ Submodule.mem_top))⟩⟩
  refine { toIsSimpleOrder := { exists_pair_ne := hnt.exists_pair_ne, eq_bot_or_eq_top := ?_ } }
  intro W; by_cases hW : W = ⊥; · exact Or.inl hW
  obtain ⟨w₀, hw₀W, hw₀⟩ := (Submodule.ne_bot_iff W).mp hW
  suffices hmain : ∀ d : ℕ, ∀ w ∈ W, w ≠ 0 → (e w).natDegree ≤ d → b 0 ∈ W by
    have hball : ∀ r : ℕ, b r ∈ W := fun r ↦ Nat.rec (hmain _ w₀ hw₀W hw₀ le_rfl) (fun r ih ↦ by
      have hy : op (qhY k q⁻¹ q) • b r = b (r + 1) := by
        change (qhInvPolyMod.actHom hq0 lam (op (qhY k q⁻¹ q))) _ = _
        dsimp [qhInvPolyMod.actHom]; rw [qhRightActionAlgHom_op_qhY, Module.Basis.constr_basis]
      exact hy ▸ W.smul_mem _ ih) r
    refine Or.inr (Submodule.eq_top_iff'.mpr fun u ↦ ?_); rw [qhInvPolyMod_rep q lam u]
    exact W.sum_mem fun i _ ↦ by
      rw [← algebraMap_smul (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ]; exact W.smul_mem _ (hball i)
  intro d; induction d with
  | zero =>
    intro w hwW hw0 hle; have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hle)
    have hc0 : (e w).coeff 0 ≠ 0 := fun h ↦ hw0 (e.injective (by rw [hc, h, map_zero, map_zero]))
    have hw_eq : w = (e w).coeff 0 • b 0 := e.injective (by dsimp only [e]; rw [map_smul, hb_eq,
      Polynomial.smul_monomial, smul_eq_mul, mul_one, Polynomial.monomial_zero_left, ← hc])
    rw [show b 0 = ((e w).coeff 0)⁻¹ • w by nth_rw 2 [hw_eq]; rw [smul_smul,
      inv_mul_cancel₀ hc0, one_smul], ← algebraMap_smul (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ]
    exact W.smul_mem _ hwW
  | succ m ih =>
    intro w hwW hw0 hle; by_cases hm : (e w).natDegree ≤ m; · exact ih w hwW hw0 hm
    have hdeg : (e w).natDegree = m + 1 := by omega
    let w' := op (qhX k q⁻¹ q) • w
    have hx (i : ℕ) : op (qhX k q⁻¹ q) • b i =
        if i = 0 then 0 else ((i : k) * q ^ (i - 1) * lam) • b (i - 1) := by
      change (qhInvPolyMod.actHom hq0 lam (op (qhX k q⁻¹ q))) _ = _
      dsimp [qhInvPolyMod.actHom]; rw [qhRightActionAlgHom_op_qhX, Module.Basis.constr_basis]
    have hcoeff (j : ℕ) :
        (e w').coeff j = (e w).coeff (j + 1) * (((j + 1 : ℕ) : k) * q ^ j * lam) := by
      change Polynomial.lcoeff k j (e (op (qhX k q⁻¹ q) • w)) = _
      conv_lhs => rw [qhInvPolyMod_rep q lam w, Finset.smul_sum]
      simp_rw [qh_op_smul_smul, map_sum, map_smul, smul_eq_mul,
        show ∀ i, qhInvPolyMod.basis k q lam i = b i from fun _ ↦ rfl]
      rw [Finset.sum_eq_single (j + 1)]
      · rw [hx (j + 1)]; simp [hb_eq, e]
      · intro i _ hij; rw [hx]; rcases i with _ | s; · simp
        have hne : s ≠ j := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero s), Nat.add_sub_cancel,
          map_smul, hb_eq]
        simp [hne]
      · intro hj; simp [Polynomial.notMem_support_iff.mp hj]
    have hlead : (e w).coeff (m + 1) ≠ 0 := hdeg ▸ Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦
      hw0 (e.injective (by rw [h0, map_zero]))
    have hw'0 : w' ≠ 0 := fun h0 ↦ by
      have hc0 : (e w').coeff m = 0 := by rw [h0, map_zero, Polynomial.coeff_zero]
      rw [hcoeff m] at hc0; exact mul_ne_zero hlead (mul_ne_zero (mul_ne_zero
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (pow_ne_zero m hq0)) hlam) hc0
    exact ih w' (W.smul_mem _ hwW) hw'0 (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦
      by rw [hcoeff N, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul])

/-- `qhInvPolyMod k q lam` is infinite-dimensional over $k$. -/
theorem qhInvPolyMod_not_finiteDimensional {k : Type*} [Field k] (q lam : k) :
    ¬ FiniteDimensional k (qhInvPolyMod k q lam) := fun _ ↦ by
  let _ : FiniteDimensional k (Polynomial k) := (qhInvPolyMod.equivPoly k q lam).finiteDimensional
  have hle := ((Polynomial.basisMonomials k).linearIndependent.comp (Fin.val :
    Fin (Module.finrank k (Polynomial k) + 1) → ℕ) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- In characteristic zero, for any $q \ne 0$, there is no finite-dimensional $z$-torsionfree
simple right $\mathcal{H}'_q$-module. -/
theorem qhInv_no_finiteDimensional_zTorsionFree_simpleModule {k : Type*} [Field k] [CharZero k]
    {q : k} (hq0 : q ≠ 0) {V : Type*} [AddCommGroup V] [Module k V]
    [Module (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V]
    [FiniteDimensional k V] [IsSimpleModule (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V]
    (hztf : IsElemRightTorsionFree (qhZ k q⁻¹ q) V) : False := by
  have _ := IsSimpleModule.nontrivial (QuantumHeisenberg k q⁻¹ q)ᵐᵒᵖ V
  let eZ : V ≃ₗ[k] V :=
    normalRightActLinearEquiv k (isNormalElement_qhZ (q := q) (inv_ne_zero hq0)) hztf
  let Zend : Module.End k V := eZ.toLinearMap
  let Zinv : Module.End k V := eZ.symm.toLinearMap
  let Xend : Module.End k V := qhInvRightActEnd (V := V) (qhX k q⁻¹ q)
  let Yend : Module.End k V := qhInvRightActEnd (V := V) (qhY k q⁻¹ q)
  have hZend (v : V) : Zend v = op (qhZ k q⁻¹ q) • v := normalRightActLinearEquiv_apply _ _ _ v
  have hZZ (v : V) : Zend (Zinv v) = v := eZ.apply_symm_apply v
  have hZinvZ_pt (v : V) : Zinv (Zend v) = v := eZ.symm_apply_apply v
  have hZinvZ : Zinv ∘ₗ Zend = LinearMap.id := LinearMap.ext hZinvZ_pt
  have hXZ : Xend ∘ₗ Zend = q • (Zend ∘ₗ Xend) := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hZend]
    change op (qhX k q⁻¹ q) • op (qhZ k q⁻¹ q) • v = q • (op (qhZ k q⁻¹ q) • op (qhX k q⁻¹ q) • v)
    rw [← mul_smul, ← op_mul, qhZ_mul_qhX, inv_inv, op_smul, IsScalarTower.smul_assoc, op_mul,
      mul_smul]
  have hZXinv : Zinv ∘ₗ Xend = q • (Xend ∘ₗ Zinv) := LinearMap.ext fun v ↦ by
    calc (Zinv ∘ₗ Xend) v = Zinv (Xend (Zend (Zinv v))) := by rw [LinearMap.comp_apply, hZZ]
      _ = Zinv (q • (Zend (Xend (Zinv v)))) := by
        congr 1; exact DFunLike.congr_fun hXZ (Zinv v)
      _ = q • Zinv (Zend (Xend (Zinv v))) := map_smul Zinv q _
      _ = (q • (Xend ∘ₗ Zinv)) v := by rw [hZinvZ_pt]; rfl
  have hrel : Xend ∘ₗ Yend - q • (Yend ∘ₗ Xend) = Zend := LinearMap.ext fun v ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hZend]
    change op (qhX k q⁻¹ q) • op (qhY k q⁻¹ q) • v -
      q • (op (qhY k q⁻¹ q) • op (qhX k q⁻¹ q) • v) = op (qhZ k q⁻¹ q) • v
    rw [← mul_smul, ← op_mul, ← mul_smul, ← op_mul, ← IsScalarTower.smul_assoc, ← op_smul,
      ← sub_smul, ← op_sub, qhY_mul_qhX_sub]
  have hid : Zinv ∘ₗ (Xend ∘ₗ Yend) - q • ((Zinv ∘ₗ Yend) ∘ₗ Xend) = LinearMap.id := by
    rw [← hZinvZ, ← hrel, LinearMap.comp_sub, LinearMap.comp_smul, LinearMap.comp_assoc]
  have htr : LinearMap.trace k V (LinearMap.id : Module.End k V) = 0 := by
    rw [← hid, map_sub, map_smul, smul_eq_mul]
    have hcyc : LinearMap.trace k V ((Zinv ∘ₗ Yend) ∘ₗ Xend) =
        LinearMap.trace k V ((Xend ∘ₗ Zinv) ∘ₗ Yend) := by
      simpa only [Module.End.mul_eq_comp, LinearMap.comp_assoc] using
        LinearMap.trace_mul_comm (R := k) (M := V) (Zinv ∘ₗ Yend) Xend
    rw [hcyc, ← smul_eq_mul, ← map_smul, ← LinearMap.smul_comp, ← hZXinv, LinearMap.comp_assoc,
      sub_self]
  rw [LinearMap.trace_id] at htr
  exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne' htr

/-- In characteristic zero, for any $q \ne 0$, $\mathcal{H}'_q$ is not a PI algebra. -/
theorem qhInv_not_isPI_of_charZero {k : Type*} [Field k] [CharZero k] {q : k} (hq0 : q ≠ 0) :
    ¬ Algebra.IsPI k (QuantumHeisenberg k q⁻¹ q) := fun hPI ↦ by
  obtain ⟨f, hf, hsat⟩ := Algebra.isPI_iff_exists_ne_zero.mp hPI
  obtain ⟨⟨c, hc1, hsat_c⟩, _⟩ := Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf le_rfl hsat
  let L := AlgebraicClosure k; let qL := algebraMap k L q
  have hqL0 : qL ≠ 0 := (map_ne_zero_iff (algebraMap k L) (algebraMap k L).injective).mpr hq0
  have _ : CharZero L := (CharP.ringChar_zero_iff_CharZero L).mp
    ((Algebra.ringChar_eq k L).symm.trans ((CharP.ringChar_zero_iff_CharZero k).mpr inferInstance))
  have _ : Algebra.IsPI L (QuantumHeisenberg L qL⁻¹ qL) := Algebra.IsPI.of_satisfiesPoly_fin
    (FreeAlgebra.isMonic_multilinearPoly (by simp [hc1])).hasUnitWordCoeff
    ((AlgEquiv.satisfiesPoly_iff
      (map_inv₀ (algebraMap k L) q ▸ qhInvBaseChangeAlgEquiv k L q⁻¹ q)).mp
      (Algebra.SatisfiesPoly.baseChange_algebra_of_multilinear L hsat_c).1)
  let _ := qh_isPrimeRing (inv_ne_zero hqL0) hqL0
  let _ := qhInvPolyMod.instModule (k := L) (q := qL) (lam := 1) hqL0
  let _ := qhInvPolyMod.instIsScalarTower (k := L) (q := qL) (lam := 1) hqL0
  let _ := qhInvPolyMod_isSimpleModule hqL0 (one_ne_zero (α := L))
  exact qhInvPolyMod_not_finiteDimensional qL 1
    (IsSimpleModule.finrank_le_piDegree_mulOpposite_of_isPrimeRing_of_finiteType L
      (A := QuantumHeisenberg L qL⁻¹ qL) (V := qhInvPolyMod L qL 1)).1

/-- **Erratum counterexample** (Section 9, `arXiv:2402.03793v1`): over $\overline{\mathbb{Q}}$
(`AlgebraicClosure ℚ`) with $q = -1$, $\lambda = 1$, $z^2 - 1 \ne 0$ annihilates the simple
$\mathcal{H}'_{-1}$-module $\overline{\mathbb{Q}}[t]$. -/
theorem erratum_inv_poly_annihilator_counterexample :
    let k := AlgebraicClosure ℚ
    let _ := qhInvPolyMod.instModule (k := k) (q := (-1 : k)) (lam := 1) (by norm_num)
    let _ := qhInvPolyMod.instIsScalarTower (k := k) (q := (-1 : k)) (lam := 1) (by norm_num)
    let w := qhZ k (-1 : k)⁻¹ (-1 : k) ^ 2 - 1
    IsAlgClosed k ∧ CharZero k ∧ IsPrimitiveRoot (-1 : k) 2 ∧
      IsSimpleModule (QuantumHeisenberg k (-1 : k)⁻¹ (-1 : k))ᵐᵒᵖ (qhInvPolyMod k (-1) 1) ∧
      w ≠ 0 ∧ ∀ v : qhInvPolyMod k (-1) 1, op w • v = 0 := by
  intro k
  let _ := qhInvPolyMod.instModule (k := k) (q := (-1 : k)) (lam := 1) (by norm_num)
  let _ := qhInvPolyMod.instIsScalarTower (k := k) (q := (-1 : k)) (lam := 1) (by norm_num)
  have hrc : ringChar k = 0 :=
    (Algebra.ringChar_eq ℚ k).symm.trans ((CharP.ringChar_zero_iff_CharZero ℚ).mpr inferInstance)
  have _ : CharZero k := (CharP.ringChar_zero_iff_CharZero k).mp hrc
  have hprim : IsPrimitiveRoot (-1 : k) 2 := IsPrimitiveRoot.neg_one (R := k) 0 (by norm_num)
  have hsimp :
      IsSimpleModule (QuantumHeisenberg k (-1 : k)⁻¹ (-1 : k))ᵐᵒᵖ (qhInvPolyMod k (-1) 1) :=
    qhInvPolyMod_isSimpleModule (k := k) (by norm_num) (by norm_num)
  refine ⟨inferInstance, inferInstance, hprim, hsimp, fun hw0 ↦ ?_, fun v ↦ ?_⟩
  · have hq0 : (-1 : k) ≠ 0 := by norm_num
    have hc := congrArg (fun u ↦ (qhPBWBasis (inv_ne_zero hq0) hq0).repr u (2, 0, 0))
      ((show qhZ k (-1 : k)⁻¹ (-1 : k) ^ 2 - 1 = qhPBWBasis (inv_ne_zero hq0) hq0 (2, 0, 0) -
        qhPBWBasis (inv_ne_zero hq0) hq0 (0, 0, 0) by
        rw [qhPBWBasis_apply, qhPBWBasis_apply]; simp).symm.trans hw0)
    rw [map_sub, Module.Basis.repr_self, Module.Basis.repr_self, map_zero] at hc; simp at hc
  · have hz (r : ℕ) : op (qhZ k (-1 : k)⁻¹ (-1 : k)) • qhInvPolyMod.basis k (-1 : k) 1 r =
        ((-1 : k) ^ r) • qhInvPolyMod.basis k (-1 : k) 1 r := by
      change (qhInvPolyMod.actHom (k := k) (q := (-1 : k)) (by norm_num) 1
        (op (qhZ k (-1 : k)⁻¹ (-1 : k)))) _ = _
      dsimp [qhInvPolyMod.actHom]
      rw [qhRightActionAlgHom_op_qhZ, Module.Basis.constr_basis, one_mul]
    rw [qhInvPolyMod_rep (-1 : k) 1 v, Finset.smul_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [qh_op_smul_smul, op_sub, sub_smul, pow_two, op_mul, mul_smul, hz, qh_op_smul_smul, hz,
      smul_smul, ← pow_two, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow, op_one,
      one_smul, one_smul, sub_self, smul_zero]

/-- **Proposition 9.1** (`arXiv:2402.03793v1`, Section 9): when $q$ is a primitive $n$-th root
of unity ($0 < n$), $\mathcal{H}'_q$ is a PI algebra iff $\mathrm{char}(k) > 0$. -/
theorem qhInv_isPI_iff_posChar {k : Type*} [Field k] {q : k} {n : ℕ} (hn : 0 < n)
    (hq : IsPrimitiveRoot q n) : Algebra.IsPI k (QuantumHeisenberg k q⁻¹ q) ↔ 0 < ringChar k :=
  ⟨fun hPI ↦ Nat.pos_of_ne_zero fun h0 ↦
      let _ : CharZero k := (CharP.ringChar_zero_iff_CharZero k).mp h0
      qhInv_not_isPI_of_charZero (hq.ne_zero hn.ne') hPI,
   fun hchar ↦ qhInv_isPI_of_posChar hchar hn hq⟩

end Papers.arxiv_2402_03793

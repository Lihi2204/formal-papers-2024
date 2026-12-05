module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan Farrell, Chris Parker, "The
   connectivity of the normalising and permuting graph of a finite soluble group",
   arXiv:2411.19837, https://arxiv.org/abs/2411.19837. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Basic
public import Papers.arxiv_2411_19837.AschbacherAbelian

import PaperLib.GroupTheory.PGroup.Extraspecial
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.IntegralDomain
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.QuotientGroup.MulAut
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Aschbacher's Fixed-Point Lemma (Full Proof and Subgroup Bridge)

This module completes the formalization of Aschbacher's fixed-point lemma (Theorem 36.2 of
Aschbacher's *Finite Group Theory*, cited in Farrell and Parker (2024)) completely under
standard Lean axioms: if $p, q, r$ are distinct primes, $X$ is a group of order $r$ acting
faithfully on a finite $q$-group $Q$ which is abelian whenever $q = 2$ and $r$ is a Fermat
prime, and $V$ is a faithful $\mathrm{GF}(p)[Q \rtimes X]$-module, then $C_V(X) \ne 0$.

Building on the abelian case and linear-algebraic tools in `AschbacherAbelian`, we prove the
non-abelian extraspecial-type case by reducing to a minimal $X$-invariant subgroup $Q_0 \le Q$
not centralized by $X$, identifying $Z(Q_0) = \Phi(Q_0)$ via Maschke's theorem and the Three
Subgroups Lemma, constructing the symplectic commutator form on $\overline{Q} / Z(\overline{Q})$,
establishing that an irreducible $\overline{\mathrm{GF}(p)}[Q_0 \rtimes X]$-summand nontrivial on
$[Q_0, Q_0]$ remains irreducible on $\overline{Q}$ of dimension $q^m$ with a monomial basis of
$\mathrm{End}(\cdot)$, and applying the sum-of-squares eigenspace obstruction. We also provide
the subgroup-action bridge `aschbacher_subgroup_exists_centralizer_ne_bot` for subgroups
$N, Q, X \le G$.

## Main declarations

* `aschbacher_exists_nonzero_fixed`: full Aschbacher fixed-point lemma for faithful
  $\mathrm{GF}(p)[Q \rtimes X]$-representations.
* `aschbacher_subgroup_exists_centralizer_ne_bot`: subgroup-action formulation yielding a
  non-trivial element of an elementary abelian normal $p$-subgroup $N$ centralized by $X$.
-/

public section

namespace Papers.arxiv_2411_19837

open scoped MonoidAlgebra commutatorElement

/-! ### Section 1: Structure of Minimal Non-Abelian `X`-Invariant `q`-Groups -/

@[instance_reducible]
private def commGroupOfMulComm {G : Type*} [Group G] [IsMulCommutative G] : CommGroup G where
  mul_comm := mul_comm'

@[instance_reducible]
private def zmodModuleOfPowPrime {q : ℕ} {G : Type*} [CommGroup G]
    (hpow : ∀ g : G, g ^ q = 1) : Module (ZMod q) (Additive G) :=
  AddCommGroup.zmodModule fun u ↦ by
    rw [← ofMul_toMul u, ← ofMul_pow, hpow, ofMul_one]

private lemma semidirect_conj_inl {Q X : Type*} [Group Q] [Group X] {φ : X →* MulAut Q}
    (x : X) (a : Q) :
    SemidirectProduct.inr (φ := φ) x * SemidirectProduct.inl a *
      (SemidirectProduct.inr x)⁻¹ = SemidirectProduct.inl (φ x a) := by
  simpa using (SemidirectProduct.inl_aut (φ := φ) x a).symm

private lemma semidirect_eq_inl_mul_inr {Q X : Type*} [Group Q] [Group X] {φ : X →* MulAut Q}
    (g : Q ⋊[φ] X) : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
  ext <;> simp

private lemma minimal_nonabelian_structure {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {Q X : Type*} [Group Q] [Finite Q] [Group X] [Finite X]
    (hQ : IsPGroup q Q) (hX : Nat.card X = r) (φ : X →* MulAut Q)
    (hφ : Function.Injective φ) (hnc : ¬ IsMulCommutative Q)
    (hmin : ∀ H : Subgroup Q, H ≠ ⊤ → (∀ x : X, ∀ a ∈ H, φ x a ∈ H) →
      ∀ x : X, ∀ a ∈ H, φ x a = a) :
    Subgroup.center Q = frattini Q ∧
    (∀ x : X, ∀ a ∈ frattini Q, φ x a = a) ∧
    (∀ H : Subgroup Q, frattini Q ≤ H → (∀ x : X, ∀ a ∈ H, φ x a ∈ H) →
      H = frattini Q ∨ H = ⊤) ∧
    (∀ x₀ : X, orderOf x₀ = r →
      ∀ u : Q ⧸ frattini Q, MulAut.mapQuotient (frattini Q) (φ x₀) u = u → u = 1) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x₀, hx₀_ord, hx₀_gen⟩ := exists_generator_of_prime_card hr hX
  have hx₀_ne : x₀ ≠ 1 := fun h ↦ hr.ne_one (by rw [← hx₀_ord, h, orderOf_one])
  have hΦ_inv : ∀ x : X, ∀ a ∈ frattini Q, φ x a ∈ frattini Q := fun x a ha ↦ by
    have hch : (frattini Q).map (φ x).toMonoidHom = frattini Q :=
      (φ x).toMonoidHom_eq_coe ▸ Subgroup.characteristic_iff_map_eq.mp inferInstance (φ x)
    rw [← hch]; exact Subgroup.mem_map_of_mem _ ha
  have hΦ_ne_top : frattini Q ≠ ⊤ := fun htop ↦ by
    have hbot : (⊥ : Subgroup Q) = ⊤ :=
      frattini_nongenerating (by rw [htop, bot_sup_eq])
    exact hnc ⟨⟨fun a b ↦ by
      have ha : a = 1 := Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_top b)
      rw [ha, hb]⟩⟩
  have hΦ_fix : ∀ x : X, ∀ a ∈ frattini Q, φ x a = a := hmin (frattini Q) hΦ_ne_top hΦ_inv
  have hφΦ_ne : MulAut.mapQuotient (frattini Q) (φ x₀) ≠ 1 := fun h1 ↦ by
    have hord : orderOf (φ x₀) = r := (orderOf_injective φ hφ x₀).trans hx₀_ord
    have hcop : (orderOf (φ x₀)).Coprime q := by
      rw [hord]; exact (hr.coprime_iff_not_dvd).mpr fun hd ↦
        hqr ((hq.eq_one_or_self_of_dvd r hd).resolve_left hr.ne_one).symm
    have hφ1 : φ x₀ = 1 :=
      hQ.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime (MonoidHom.mem_ker.mpr h1) hcop
    exact hx₀_ne (hφ (hφ1.trans (map_one φ).symm))
  let QΦ := Q ⧸ frattini Q
  have : IsMulCommutative QΦ := hQ.isMulCommutative_quotient_frattini
  let _ : CommGroup QΦ := commGroupOfMulComm
  let _ : Module (ZMod q) (Additive QΦ) := zmodModuleOfPowPrime hQ.quotient_frattini_pow_eq_one
  let φΦ : X →* MulAut QΦ := (MulAut.mapQuotient (frattini Q)).comp φ
  let ρΦ : Representation (ZMod q) X (Additive QΦ) :=
    { toFun := fun x ↦ (φΦ x).toMonoidHom.toZModLinearMap q
      map_one' := LinearMap.ext fun u ↦ by simp [φΦ, MonoidHom.toZModLinearMap_apply]
      map_mul' := fun x y ↦ LinearMap.ext fun u ↦ by simp [φΦ, MonoidHom.toZModLinearMap_apply] }
  have hX_ne : (Nat.card X : ZMod q) ≠ 0 := by
    rw [hX]; intro h0
    have hd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp h0
    exact hqr ((hr.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
  have : NeZero (Nat.card X : ZMod q) := ⟨hX_ne⟩
  have hΦ_min : ∀ H : Subgroup Q, frattini Q ≤ H → (∀ x : X, ∀ a ∈ H, φ x a ∈ H) →
      H = frattini Q ∨ H = ⊤ := by
    intro H hle hHinv
    by_cases htop : H = ⊤
    · exact Or.inr htop
    · left
      let mk : Q →* QΦ := QuotientGroup.mk' (frattini Q)
      let M_sub : Submodule (ZMod q) (Additive QΦ) :=
        { carrier := {u | Additive.toMul u ∈ H.map mk}
          add_mem' := fun {u v} hu hv ↦ by
            change Additive.toMul (u + v) ∈ H.map mk
            rw [toMul_add]; exact (H.map mk).mul_mem hu hv
          zero_mem' := by
            change Additive.toMul (0 : Additive QΦ) ∈ H.map mk
            rw [toMul_zero]; exact (H.map mk).one_mem
          smul_mem' := fun c u hu ↦ by
            have hsmul : Additive.toMul (c • u) = (Additive.toMul u) ^ c.val := by
              conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
              exact toMul_nsmul c.val u
            change Additive.toMul (c • u) ∈ H.map mk
            rw [hsmul]; exact (H.map mk).pow_mem hu c.val }
      let M : Subrepresentation ρΦ :=
        { toSubmodule := M_sub
          apply_mem_toSubmodule := fun x u hu ↦ by
            rcases hu with ⟨a, ha, rfl⟩
            exact ⟨φ x a, hHinv x a ha, by
              change (φ x a : QΦ) = MulAut.mapQuotient (frattini Q) (φ x) (a : QΦ)
              exact (MulAut.mapQuotient_mk (frattini Q) (φ x) a).symm⟩ }
      let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρΦ)
      obtain ⟨M'_mod, hM'_compl⟩ := MonoidAlgebra.Submodule.exists_isCompl (iso M)
      let M' : Subrepresentation ρΦ := iso.symm M'_mod
      have hMM'_sub : IsCompl M.toSubmodule M'.toSubmodule :=
        Subrepresentation.isCompl_toSubmodule.mpr
          (iso.isCompl_iff.mpr (by simpa [M'] using hM'_compl))
      by_cases hMbot : M.toSubmodule = ⊥
      · refine le_antisymm (fun a ha ↦ ?_) hle
        have hmem : Additive.ofMul (mk a) ∈ M.toSubmodule := ⟨a, ha, rfl⟩
        rw [hMbot, Submodule.mem_bot] at hmem
        exact (QuotientGroup.eq_one_iff a).mp (congrArg Additive.toMul hmem)
      · exfalso
        have hM'_ne_top : M'.toSubmodule ≠ ⊤ := fun hT ↦ hMbot <| by
          rw [← inf_top_eq M.toSubmodule, ← hT, hMM'_sub.inf_eq_bot]
        let H' : Subgroup Q :=
          { carrier := {a : Q | Additive.ofMul (mk a) ∈ M'.toSubmodule}
            one_mem' := by
              change Additive.ofMul (mk 1) ∈ M'.toSubmodule
              rw [map_one, ofMul_one]; exact M'.toSubmodule.zero_mem
            mul_mem' := fun {a b} ha hb ↦ by
              simpa [mk, map_mul, ofMul_mul] using M'.toSubmodule.add_mem ha hb
            inv_mem' := fun {a} ha ↦ by
              change Additive.ofMul (mk a⁻¹) ∈ M'.toSubmodule
              rw [map_inv, ofMul_inv]; exact M'.toSubmodule.neg_mem ha }
        have hH'_ne_top : H' ≠ ⊤ := fun hH'top ↦ hM'_ne_top <| eq_top_iff.mpr fun u _ ↦ by
          obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
          have hmem : a ∈ H' := hH'top.symm ▸ Subgroup.mem_top a
          have hu_eq : u = Additive.ofMul (mk a) :=
            (ofMul_toMul u).symm.trans (congrArg Additive.ofMul ha.symm)
          exact hu_eq.symm ▸ hmem
        have hH'_inv : ∀ x : X, ∀ a ∈ H', φ x a ∈ H' := fun x a ha ↦ by
          have h1 : Additive.ofMul (MulAut.mapQuotient (frattini Q) (φ x) (a : QΦ)) ∈
              M'.toSubmodule := M'.apply_mem_toSubmodule x ha
          change Additive.ofMul ((φ x a : QΦ)) ∈ M'.toSubmodule
          rwa [← MulAut.mapQuotient_mk (frattini Q) (φ x) a]
        have hH_fix := hmin H htop hHinv
        have hH'_fix := hmin H' hH'_ne_top hH'_inv
        have hsup_top : H ⊔ H' = ⊤ := eq_top_iff.mpr fun a _ ↦ by
          have hmem : Additive.ofMul (mk a) ∈ M.toSubmodule ⊔ M'.toSubmodule :=
            hMM'_sub.sup_eq_top.symm ▸ Submodule.mem_top
          rw [Submodule.mem_sup] at hmem
          obtain ⟨u, hu, v, hv, huv⟩ := hmem
          rcases hu with ⟨b, hb, hbu⟩
          obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
          have hc_mem : c ∈ H' := by
            change Additive.ofMul (c : QΦ) ∈ M'.toSubmodule
            rw [hc, ofMul_toMul]; exact hv
          have hmk_eq : mk (b * c) = mk a := by
            have h1 := congrArg Additive.toMul huv
            rw [toMul_add, toMul_ofMul] at h1
            change mk b * mk c = mk a
            have hbu' : mk b = Additive.toMul u := hbu
            have hc' : mk c = Additive.toMul v := hc
            rw [hbu', hc']; exact h1
          have hdiff : (b * c)⁻¹ * a ∈ frattini Q := (QuotientGroup.eq).mp hmk_eq
          have hmul : a = b * c * ((b * c)⁻¹ * a) := by group
          rw [hmul]
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hb)
            (Subgroup.mem_sup_right hc_mem)) (Subgroup.mem_sup_left (hle hdiff))
        have hall_fix : ∀ a : Q, φ x₀ a = a := fun a ↦ by
          let Fix : Subgroup Q :=
            { carrier := {y : Q | φ x₀ y = y}
              one_mem' := map_one _
              mul_mem' := fun {u v} hu hv ↦ by
                change φ x₀ (u * v) = u * v; rw [map_mul, hu, hv]
              inv_mem' := fun {u} hu ↦ by
                change φ x₀ u⁻¹ = u⁻¹; rw [map_inv, hu] }
          have hle_fix : H ⊔ H' ≤ Fix :=
            sup_le (fun y hy ↦ hH_fix x₀ y hy) (fun y hy ↦ hH'_fix x₀ y hy)
          exact hle_fix (hsup_top.symm ▸ Subgroup.mem_top a)
        exact hx₀_ne (hφ ((MulEquiv.ext hall_fix).trans (map_one φ).symm))
  have hQ_comm_X_top :
      Subgroup.closure {g : Q | ∃ (x : X) (a : Q), φ x a * a⁻¹ = g} = ⊤ := by
    let C : Subgroup Q := Subgroup.closure {g : Q | ∃ (x : X) (a : Q), φ x a * a⁻¹ = g}
    have hC_inv : ∀ y : X, ∀ g ∈ C, φ y g ∈ C := fun y g hg ↦
      Subgroup.closure_induction (p := fun g _ ↦ φ y g ∈ C)
        (by
          rintro _ ⟨x, a, rfl⟩
          have hrew : φ y (φ x a * a⁻¹) = (φ (y * x) a * a⁻¹) * (φ y a * a⁻¹)⁻¹ := by
            simp only [map_mul, map_inv, MulAut.mul_apply]; group
          rw [hrew]
          exact C.mul_mem (Subgroup.subset_closure ⟨y * x, a, rfl⟩)
            (C.inv_mem (Subgroup.subset_closure ⟨y, a, rfl⟩)))
        (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_mul]; exact C.mul_mem h1 h2)
        (fun _ _ h1 ↦ by rw [map_inv]; exact C.inv_mem h1) hg
    have hsup_inv : ∀ y : X, ∀ g ∈ C ⊔ frattini Q, φ y g ∈ C ⊔ frattini Q := fun y ↦
      (sup_le (fun a ha ↦ Subgroup.mem_sup_left (hC_inv y a ha))
        (fun a ha ↦ Subgroup.mem_sup_right (hΦ_inv y a ha)) :
        C ⊔ frattini Q ≤ (C ⊔ frattini Q).comap (φ y).toMonoidHom)
    rcases hΦ_min (C ⊔ frattini Q) le_sup_right hsup_inv with hle | htop
    · exfalso
      have hC_le : C ≤ frattini Q := hle ▸ le_sup_left
      refine hφΦ_ne (MulEquiv.ext fun u ↦ ?_)
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
      rw [MulAut.mapQuotient_mk, MulAut.one_apply, QuotientGroup.eq]
      have hmem : (φ x₀ a * a⁻¹)⁻¹ ∈ frattini Q :=
        (frattini Q).inv_mem (hC_le (Subgroup.subset_closure ⟨x₀, a, rfl⟩))
      have hconj := (inferInstance : (frattini Q).Normal).conj_mem _ hmem (φ x₀ a)⁻¹
      have hrew : (φ x₀ a)⁻¹ * (φ x₀ a * a⁻¹)⁻¹ * ((φ x₀ a)⁻¹)⁻¹ = (φ x₀ a)⁻¹ * a := by group
      exact hrew ▸ hconj
    · exact frattini_nongenerating htop
  have hΦ_le_center : frattini Q ≤ Subgroup.center Q := by
    let H₁ : Subgroup (Q ⋊[φ] X) := (⊤ : Subgroup Q).map SemidirectProduct.inl
    let H₂ : Subgroup (Q ⋊[φ] X) := (⊤ : Subgroup X).map SemidirectProduct.inr
    let H₃ : Subgroup (Q ⋊[φ] X) := (frattini Q).map SemidirectProduct.inl
    have h23 : ⁅H₂, H₃⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      rintro _ ⟨x, -, rfl⟩ _ ⟨a, ha, rfl⟩
      change SemidirectProduct.inl a * SemidirectProduct.inr x =
        SemidirectProduct.inr x * SemidirectProduct.inl a
      have h1 := semidirect_conj_inl (φ := φ) x a
      rw [hΦ_fix x a ha] at h1
      calc SemidirectProduct.inl a * SemidirectProduct.inr x
          = (SemidirectProduct.inr x * SemidirectProduct.inl a *
              (SemidirectProduct.inr x)⁻¹) * SemidirectProduct.inr x := by rw [h1]
        _ = SemidirectProduct.inr x * SemidirectProduct.inl a := by group
    have h31_le : ⁅H₃, H₁⁆ ≤ H₃ := by
      rw [Subgroup.commutator_le]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, -, rfl⟩
      refine ⟨⁅a, b⁆, hQ.commutator_le_frattini ?_, by simp [commutatorElement_def]⟩
      rw [_root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    have h123 : ⁅⁅H₁, H₂⁆, H₃⁆ = ⊥ :=
      Subgroup.commutator_commutator_eq_bot_of_rotate
        (by rw [h23, Subgroup.commutator_bot_left])
        (le_bot_iff.mp ((Subgroup.commutator_mono h31_le le_rfl).trans
          (by rw [Subgroup.commutator_comm, h23])))
    have hH₁_le : H₁ ≤ ⁅H₁, H₂⁆ := by
      rintro _ ⟨a, -, rfl⟩
      have ha : a ∈ Subgroup.closure {g : Q | ∃ (x : X) (b : Q), φ x b * b⁻¹ = g} :=
        hQ_comm_X_top.symm ▸ Subgroup.mem_top a
      refine Subgroup.closure_induction (p := fun y _ ↦ SemidirectProduct.inl (φ := φ) y ∈ ⁅H₁, H₂⁆)
        (by
          rintro _ ⟨x, b, rfl⟩
          have heq : SemidirectProduct.inl (φ := φ) (φ x b * b⁻¹) =
              ⁅SemidirectProduct.inr (φ := φ) x, SemidirectProduct.inl b⁆ := by
            rw [map_mul, map_inv, ← semidirect_conj_inl, commutatorElement_def]
          rw [heq, Subgroup.commutator_comm]
          exact Subgroup.commutator_mem_commutator
            ⟨x, Subgroup.mem_top x, rfl⟩ ⟨b, Subgroup.mem_top b, rfl⟩)
        (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_mul]; exact Subgroup.mul_mem _ h1 h2)
        (fun _ _ h1 ↦ by rw [map_inv]; exact Subgroup.inv_mem _ h1) ha
    have h13 : ⁅H₁, H₃⁆ = ⊥ :=
      le_bot_iff.mp ((Subgroup.commutator_mono hH₁_le le_rfl).trans h123.le)
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at h13
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro a
    have hcomm := h13 ⟨a, Subgroup.mem_top a, rfl⟩ (SemidirectProduct.inl z) ⟨z, hz, rfl⟩
    exact SemidirectProduct.inl_injective (by simpa [map_mul] using hcomm.symm)
  have hZ_eq_Φ : Subgroup.center Q = frattini Q := by
    have hZ_inv : ∀ x : X, ∀ a ∈ Subgroup.center Q, φ x a ∈ Subgroup.center Q := fun x a ha ↦ by
      rw [Subgroup.mem_center_iff] at ha ⊢; intro b
      calc b * φ x a = φ x ((φ x).symm b * a) := by simp
        _ = φ x (a * (φ x).symm b) := by rw [ha]
        _ = φ x a * b := by simp
    have hZ_ne_top : Subgroup.center Q ≠ ⊤ := fun htop ↦ hnc ⟨⟨fun a b ↦
      (Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top a) b).symm⟩⟩
    exact (hΦ_min (Subgroup.center Q) hΦ_le_center hZ_inv).resolve_right hZ_ne_top
  refine ⟨hZ_eq_Φ, hΦ_fix, hΦ_min, fun x₁ hx₁_ord u hu ↦ ?_⟩
  have hx₁_ne : x₁ ≠ 1 := fun h ↦ hr.ne_one (by rw [← hx₁_ord, h, orderOf_one])
  let F : Subgroup Q :=
    { carrier := {a : Q | MulAut.mapQuotient (frattini Q) (φ x₁) (a : QΦ) = (a : QΦ)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change MulAut.mapQuotient (frattini Q) (φ x₁) ((a * b : Q) : QΦ) = ((a * b : Q) : QΦ)
        rw [QuotientGroup.mk_mul, map_mul, ha, hb]
      inv_mem' := fun {a} ha ↦ by
        change MulAut.mapQuotient (frattini Q) (φ x₁) ((a⁻¹ : Q) : QΦ) = ((a⁻¹ : Q) : QΦ)
        rw [QuotientGroup.mk_inv, map_inv, ha] }
  have hΦ_le_F : frattini Q ≤ F := fun a ha ↦ by
    change MulAut.mapQuotient (frattini Q) (φ x₁) (a : QΦ) = (a : QΦ)
    rw [MulAut.mapQuotient_mk, hΦ_fix x₁ a ha]
  have hF_inv : ∀ x : X, ∀ a ∈ F, φ x a ∈ F := fun x a ha ↦ by
    have hx_comm : x₁ * x = x * x₁ := by
      have : Fact r.Prime := ⟨hr⟩
      have : IsCyclic X := isCyclic_of_prime_card hX
      exact (IsCyclic.commGroup (α := X)).mul_comm x₁ x
    change MulAut.mapQuotient (frattini Q) (φ x₁) (φ x a : QΦ) = (φ x a : QΦ)
    rw [← MulAut.mapQuotient_mk (frattini Q) (φ x) a,
      ← MulAut.mul_apply, ← map_mul, ← map_mul, hx_comm, map_mul, map_mul, MulAut.mul_apply, ha]
  have hF_ne_top : F ≠ ⊤ := fun htop ↦ by
    have hord : orderOf (φ x₁) = r := (orderOf_injective φ hφ x₁).trans hx₁_ord
    have hcop : (orderOf (φ x₁)).Coprime q := by
      rw [hord]; exact (hr.coprime_iff_not_dvd).mpr fun hd ↦
        hqr ((hq.eq_one_or_self_of_dvd r hd).resolve_left hr.ne_one).symm
    have hker : φ x₁ ∈ (MulAut.mapQuotient (frattini Q)).ker :=
      (MulAut.mem_ker_mapQuotient_iff (frattini Q)).mpr fun a ↦ by
        have h1 : a ∈ F := htop.symm ▸ Subgroup.mem_top a
        simpa [F, MulAut.mapQuotient_mk] using h1
    exact hx₁_ne (hφ ((hQ.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime hker hcop).trans
      (map_one φ).symm))
  have hF_eq : F = frattini Q := (hΦ_min F hΦ_le_F hF_inv).resolve_right hF_ne_top
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
  exact (QuotientGroup.eq_one_iff a).mpr (hF_eq ▸ hu)

/-! ### Section 2: Irreducible Summands, Symplectic Commutator Form, and Endomorphism Basis -/

private lemma exists_isIrreducible_subrep_ne_one {K G : Type*} [Field K] [Group G] [Finite G]
    (hG : (Nat.card G : K) ≠ 0) :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (σ : Representation K G W) (g₀ : G), Module.finrank K W = n → σ g₀ ≠ 1 →
      ∃ S : Subrepresentation σ, S.toRepresentation.IsIrreducible ∧ S.toRepresentation g₀ ≠ 1 := by
  have : NeZero (Nat.card G : K) := ⟨hG⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ σ g₀ hdim hg₀
    have hpos : 0 < n := by
      by_contra h0; push Not at h0
      have : Subsingleton W := Module.finrank_zero_iff.mp (hdim.trans (Nat.eq_zero_of_le_zero h0))
      exact hg₀ (LinearMap.ext fun w ↦ Subsingleton.elim _ _)
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (M := W) (hdim.symm ▸ hpos)
    obtain ⟨S₁, hS₁_atom⟩ := Representation.exists_isAtom σ
    have hS₁_irr : S₁.toRepresentation.IsIrreducible :=
      Representation.isIrreducible_toRepresentation_of_isAtom hS₁_atom
    by_cases h1 : S₁.toRepresentation g₀ ≠ 1
    · exact ⟨S₁, hS₁_irr, h1⟩
    · push Not at h1
      let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)
      obtain ⟨T_mod, hT_compl⟩ := MonoidAlgebra.Submodule.exists_isCompl (iso S₁)
      let T : Subrepresentation σ := iso.symm T_mod
      have hST_sub : IsCompl S₁.toSubmodule T.toSubmodule :=
        Subrepresentation.isCompl_toSubmodule.mpr
          (iso.isCompl_iff.mpr (by simpa [T] using hT_compl))
      have hS₁_pos : 0 < Module.finrank K S₁.toSubmodule := hS₁_irr.finrank_pos
      have hdim_add : Module.finrank K S₁.toSubmodule + Module.finrank K T.toSubmodule = n := by
        rw [← hdim]
        have := Submodule.finrank_sup_add_finrank_inf_eq S₁.toSubmodule T.toSubmodule
        rw [hST_sub.sup_eq_top, hST_sub.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
        exact this.symm
      have hT_ne : T.toRepresentation g₀ ≠ 1 := fun hT1 ↦ hg₀ <| LinearMap.ext fun w ↦ by
        have hmem : w ∈ S₁.toSubmodule ⊔ T.toSubmodule :=
          hST_sub.sup_eq_top.symm ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at hmem
        obtain ⟨u, hu, v, hv, rfl⟩ := hmem
        have hu_fix : σ g₀ u = u := congrArg (fun f : Module.End K S₁.toSubmodule ↦
          (f ⟨u, hu⟩ : W)) h1
        have hv_fix : σ g₀ v = v := congrArg (fun f : Module.End K T.toSubmodule ↦
          (f ⟨v, hv⟩ : W)) hT1
        rw [map_add, hu_fix, hv_fix]; rfl
      obtain ⟨S₂, hS₂_irr, hS₂_ne⟩ := ih (Module.finrank K T.toSubmodule) (by omega)
        T.toRepresentation g₀ rfl hT_ne
      let S_lift : Subrepresentation σ :=
        { toSubmodule := S₂.toSubmodule.map T.toSubmodule.subtype
          apply_mem_toSubmodule := fun g w hw ↦ by
            rcases hw with ⟨u, hu, rfl⟩
            exact ⟨T.toRepresentation g u, S₂.apply_mem_toSubmodule g hu, rfl⟩ }
      let f_lift : S₂.toSubmodule →ₗ[K] S_lift.toSubmodule :=
        { toFun := fun u ↦ ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let e : S₂.toSubmodule ≃ₗ[K] S_lift.toSubmodule :=
        LinearEquiv.ofBijective f_lift
          ⟨fun u v h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : S_lift.toSubmodule ↦ x.1) h)),
           fun ⟨w, ⟨u, hu, hwu⟩⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hwu⟩⟩
      have he_inter : ∀ (g : G) (u : S₂.toSubmodule),
          e (S₂.toRepresentation g u) = S_lift.toRepresentation g (e u) := fun _ _ ↦ rfl
      refine ⟨S_lift, Representation.isIrreducible_of_linearEquiv e he_inter hS₂_irr, fun hEq ↦
        hS₂_ne (LinearMap.ext fun u ↦ e.injective ?_)⟩
      rw [he_inter, hEq]; rfl

private lemma commutator_symplectic_even_finrank {q : ℕ} (hq : q.Prime)
    {Qbar K : Type*} [Group Qbar] [Finite Qbar] [Field K]
    (hcomm_le : commutator Qbar ≤ Subgroup.center Qbar)
    (hcomm_ne : commutator Qbar ≠ ⊥)
    (hpow : ∀ g : Qbar, g ^ q ∈ Subgroup.center Qbar)
    (lam : Subgroup.center Qbar →* Kˣ) (hlam : Function.Injective lam) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.card (Qbar ⧸ Subgroup.center Qbar) = q ^ (2 * m) := by
  have : Fact q.Prime := ⟨hq⟩
  have hcomm_mem : ∀ x y : Qbar, ⁅x, y⁆ ∈ commutator Qbar := fun x y ↦ by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have hcomm_pow : ∀ z ∈ commutator Qbar, z ^ q = 1 := by
    let P : Subgroup Qbar :=
      { carrier := {w : Qbar | w ∈ Subgroup.center Qbar ∧ w ^ q = 1}
        one_mem' := ⟨one_mem _, one_pow q⟩
        mul_mem' := fun {a b} ha hb ↦ ⟨mul_mem ha.1 hb.1, by
          rw [(Commute.symm (Subgroup.mem_center_iff.mp ha.1 b)).mul_pow, ha.2, hb.2, mul_one]⟩
        inv_mem' := fun {a} ha ↦ ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have hle : commutator Qbar ≤ P := by
      rw [_root_.commutator_def, Subgroup.commutator_le]
      exact fun x _ y _ ↦ ⟨hcomm_le (hcomm_mem x y), by
        rw [← commutatorElement_pow_left_of_commutator_le_center hcomm_le,
          commutatorElement_eq_one_iff_mul_comm.mpr
            (Subgroup.mem_center_iff.mp (hpow x) y).symm]⟩
    exact fun z hz ↦ (hle hz).2
  have hcyc : IsCyclic (commutator Qbar) :=
    isCyclic_of_injective_ringHom
      ((Units.coeHom K).comp (lam.comp (Subgroup.inclusion hcomm_le)))
      (Units.val_injective.comp (hlam.comp (Subgroup.inclusion_injective hcomm_le)))
  obtain ⟨z₀, hz₀_gen⟩ := IsCyclic.exists_generator (α := commutator Qbar)
  have hord_eq_card : orderOf z₀ = Nat.card (commutator Qbar) :=
    orderOf_eq_card_of_forall_mem_zpowers hz₀_gen
  have hz₀_pow : z₀ ^ q = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow, Subgroup.coe_one]; exact hcomm_pow z₀.1 z₀.2)
  have hcard_dvd : Nat.card (commutator Qbar) ∣ q :=
    hord_eq_card ▸ orderOf_dvd_of_pow_eq_one hz₀_pow
  have hcard_ne1 : Nat.card (commutator Qbar) ≠ 1 := fun h1 ↦
    hcomm_ne (Subgroup.eq_bot_of_card_eq _ h1)
  have hcard_comm : Nat.card (commutator Qbar) = q :=
    (hq.eq_one_or_self_of_dvd _ hcard_dvd).resolve_left hcard_ne1
  have hz₀_ord : orderOf z₀ = q := hord_eq_card.trans hcard_comm
  have : IsMulCommutative (Qbar ⧸ Subgroup.center Qbar) :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center Qbar)).mpr
      hcomm_le
  let _ : CommGroup (Qbar ⧸ Subgroup.center Qbar) := commGroupOfMulComm
  let _ : Module (ZMod q) (Additive (Qbar ⧸ Subgroup.center Qbar)) :=
    zmodModuleOfPowPrime fun u ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
      rw [← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).mpr (hpow x)]
  have : Module.Finite (ZMod q) (Additive (Qbar ⧸ Subgroup.center Qbar)) :=
    Module.Finite.of_finite
  let qc : (Qbar ⧸ Subgroup.center Qbar) → (Qbar ⧸ Subgroup.center Qbar) → commutator Qbar :=
    Quotient.lift₂ (fun x y : Qbar ↦ ⟨⁅x, y⁆, hcomm_mem x y⟩) fun x₁ y₁ x₂ y₂ hx hy ↦
      Subtype.ext <| (TauCeti.commutatorElement_mul_mul_of_mem_center
        (QuotientGroup.leftRel_apply.mp hx) (QuotientGroup.leftRel_apply.mp hy)).symm.trans <|
        by rw [mul_inv_cancel_left, mul_inv_cancel_left]
  let fMul : commutator Qbar →* Multiplicative (ZMod q) :=
    { toFun := fun w ↦ Multiplicative.ofAdd (TauCeti.cyclicLog z₀ hz₀_gen w : ZMod q)
      map_one' := by
        rw [show (1 : commutator Qbar) = z₀ ^ 0 from (pow_zero _).symm,
          TauCeti.cyclicLog_pow, Nat.zero_mod, Nat.cast_zero, ofAdd_zero]
      map_mul' := fun a b ↦ by
        rw [TauCeti.cyclicLog_mul, hz₀_ord, ZMod.natCast_mod, Nat.cast_add, ofAdd_add] }
  let log : Additive (commutator Qbar) →+ ZMod q :=
    (AddEquiv.additiveMultiplicative (ZMod q)).toAddMonoidHom.comp fMul.toAdditive
  have hsmul : ∀ (c : ZMod q) (u : Additive (Qbar ⧸ Subgroup.center Qbar)),
      Additive.toMul (c • u) = (Additive.toMul u) ^ c.val := fun c u ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact toMul_nsmul c.val u
  let B : Additive (Qbar ⧸ Subgroup.center Qbar) →ₗ[ZMod q]
      Additive (Qbar ⧸ Subgroup.center Qbar) →ₗ[ZMod q] ZMod q :=
    LinearMap.mk₂ (ZMod q) (fun u v ↦ log (Additive.ofMul (qc u.toMul v.toMul)))
      (fun u₁ u₂ v ↦ by
        rw [toMul_add, show qc (u₁.toMul * u₂.toMul) v.toMul = qc u₁.toMul v.toMul *
          qc u₂.toMul v.toMul from Quotient.inductionOn₃ u₁.toMul u₂.toMul v.toMul fun x₁ x₂ y ↦
            Subtype.ext (commutatorElement_mul_left_of_commutator_le_center hcomm_le x₁ x₂ y),
          ofMul_mul, map_add])
      (fun c u v ↦ by
        rw [hsmul, show qc (u.toMul ^ c.val) v.toMul = qc u.toMul v.toMul ^ c.val from
          Quotient.inductionOn₂ u.toMul v.toMul fun x y ↦ Subtype.ext
            (commutatorElement_pow_left_of_commutator_le_center hcomm_le x y c.val),
          ofMul_pow, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, smul_eq_mul])
      (fun u v₁ v₂ ↦ by
        rw [toMul_add, show qc u.toMul (v₁.toMul * v₂.toMul) = qc u.toMul v₁.toMul *
          qc u.toMul v₂.toMul from Quotient.inductionOn₃ u.toMul v₁.toMul v₂.toMul fun x y₁ y₂ ↦
            Subtype.ext (commutatorElement_mul_right_of_commutator_le_center hcomm_le x y₁ y₂),
          ofMul_mul, map_add])
      (fun c u v ↦ by
        rw [hsmul, show qc u.toMul (v.toMul ^ c.val) = qc u.toMul v.toMul ^ c.val from
          Quotient.inductionOn₂ u.toMul v.toMul fun x y ↦ Subtype.ext
            (commutatorElement_pow_right_of_commutator_le_center hcomm_le x y c.val),
          ofMul_pow, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, smul_eq_mul])
  have hpow_B : ∀ x y : Qbar,
      z₀ ^ (B (Additive.ofMul (x : Qbar ⧸ Subgroup.center Qbar))
        (Additive.ofMul (y : Qbar ⧸ Subgroup.center Qbar))).val = ⟨⁅x, y⁆, hcomm_mem x y⟩ :=
    fun x y ↦ by
      let w : commutator Qbar := ⟨⁅x, y⁆, hcomm_mem x y⟩
      change z₀ ^ ((TauCeti.cyclicLog z₀ hz₀_gen w : ZMod q)).val = w
      have hlt : TauCeti.cyclicLog z₀ hz₀_gen w < q := by
        simpa [hz₀_ord] using TauCeti.cyclicLog_lt z₀ hz₀_gen w
      rw [ZMod.val_natCast_of_lt hlt]
      exact TauCeti.pow_cyclicLog z₀ hz₀_gen w
  have hAlt : LinearMap.BilinForm.IsAlt B := fun u ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
    have hu : u = Additive.ofMul (x : Qbar ⧸ Subgroup.center Qbar) :=
      (ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)
    rw [hu]
    have hpow0 : z₀ ^ (B (Additive.ofMul (x : Qbar ⧸ Subgroup.center Qbar))
        (Additive.ofMul (x : Qbar ⧸ Subgroup.center Qbar))).val = z₀ ^ 0 := by
      rw [hpow_B, pow_zero]; exact Subtype.ext (commutatorElement_self x)
    have hmod := pow_eq_pow_iff_modEq.mp hpow0
    rw [Nat.ModEq, hz₀_ord, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.zero_mod] at hmod
    exact ZMod.val_injective q (hmod.trans ZMod.val_zero.symm)
  have hSep : B.SeparatingLeft := fun u hu ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
    have hu_eq : u = Additive.ofMul (x : Qbar ⧸ Subgroup.center Qbar) :=
      (ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)
    have hxZ : x ∈ Subgroup.center Qbar := Subgroup.mem_center_iff.mpr fun y ↦ by
      have h0 := hu (Additive.ofMul (y : Qbar ⧸ Subgroup.center Qbar))
      rw [hu_eq] at h0
      have h1 := hpow_B x y
      rw [h0, ZMod.val_zero, pow_zero] at h1
      exact (commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val h1).symm).symm
    rw [hu_eq, (QuotientGroup.eq_one_iff x).mpr hxZ, ofMul_one]
  obtain ⟨m, hm⟩ := hAlt.even_finrank_of_separatingLeft hSep
  have hcard : Nat.card (Qbar ⧸ Subgroup.center Qbar) = q ^ (2 * m) := by
    have h1 : Nat.card (Qbar ⧸ Subgroup.center Qbar) =
        q ^ Module.finrank (ZMod q) (Additive (Qbar ⧸ Subgroup.center Qbar)) := by
      rw [← Nat.card_congr Additive.toMul, Module.natCard_eq_pow_finrank (K := ZMod q),
        Nat.card_zmod]
    rw [h1, hm, two_mul]
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hcard1 : Nat.card (Qbar ⧸ Subgroup.center Qbar) = 1 := by
      rw [hcard, show m = 0 by omega]; simp
    have hsub : Subsingleton (Qbar ⧸ Subgroup.center Qbar) :=
      Finite.card_le_one_iff_subsingleton.mp hcard1.le
    have htop : Subgroup.center Qbar = ⊤ := eq_top_iff.mpr fun x _ ↦
      (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)
    exact hcomm_ne (le_bot_iff.mp <| by
      rw [_root_.commutator_def, Subgroup.commutator_le]
      intro a _ b _
      exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top b) a)))
  exact ⟨m, hm1, hcard⟩

private lemma basis_end_of_isIrreducible_central_scalar {K Qbar M : Type*}
    [Field K] [IsAlgClosed K] [Group Qbar]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (hcomm_le : commutator Qbar ≤ Subgroup.center Qbar)
    (lam : Subgroup.center Qbar →* Kˣ) (hlam : Function.Injective lam)
    (g : (Qbar ⧸ Subgroup.center Qbar) → Qbar)
    (hg_mk : ∀ i : Qbar ⧸ Subgroup.center Qbar, (g i : Qbar ⧸ Subgroup.center Qbar) = i)
    (σ : Representation K Qbar M) (hσ_irr : σ.IsIrreducible)
    (hσ_Z : ∀ (z : Subgroup.center Qbar) (v : M), σ z.1 v = (lam z : K) • v) :
    LinearIndependent K (fun i ↦ σ (g i)) ∧
      Submodule.span K (Set.range fun i ↦ σ (g i)) = ⊤ := by
  classical
  have : Nontrivial M := hσ_irr.nontrivial
  have hσ_Z_eq : ∀ z : Subgroup.center Qbar, σ z.1 = (lam z : K) • (1 : Module.End K M) :=
    fun z ↦ LinearMap.ext fun v ↦ hσ_Z z v
  have hcomm_mem : ∀ x y : Qbar, ⁅x, y⁆ ∈ Subgroup.center Qbar := fun x y ↦
    hcomm_le (_root_.commutator_def Qbar ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have hind : LinearIndependent K (fun i ↦ σ (g i)) := by
    rw [linearIndependent_iff']
    intro s c hsum
    induction hn : s.card using Nat.strong_induction_on generalizing s c with
    | ind n ih =>
      intro i₀ hi₀
      by_contra hc₀
      by_cases hcard1 : s.card = 1
      · obtain ⟨i₁, rfl⟩ := Finset.card_eq_one.mp hcard1
        have heq : i₀ = i₁ := Finset.mem_singleton.mp hi₀
        subst heq
        rw [Finset.sum_singleton] at hsum
        have hσ0 : σ (g i₀) = 0 := (smul_eq_zero.mp hsum).resolve_left hc₀
        have h10 : (1 : Module.End K M) = 0 := by
          calc (1 : Module.End K M) = σ (g i₀ * (g i₀)⁻¹) := by simp
            _ = σ (g i₀) * σ (g i₀)⁻¹ := map_mul σ _ _
            _ = 0 := by rw [hσ0, zero_mul]
        obtain ⟨v, hv⟩ := exists_ne (0 : M)
        exact hv (by simpa using LinearMap.congr_fun h10 v)
      · obtain ⟨i₁, hi₁, hne⟩ : ∃ i₁ ∈ s, i₁ ≠ i₀ := by
          by_contra hall; push Not at hall
          exact hcard1 (by
            rw [show s = {i₀} from Finset.ext fun i ↦ by
              simp only [Finset.mem_singleton]; exact ⟨hall i, fun h ↦ h ▸ hi₀⟩,
              Finset.card_singleton])
        have hnotZ : (g i₀)⁻¹ * g i₁ ∉ Subgroup.center Qbar := fun hZ ↦ hne <| by
          have hq := (QuotientGroup.eq (s := Subgroup.center Qbar)).mpr hZ
          rw [hg_mk i₀, hg_mk i₁] at hq
          exact hq.symm
        obtain ⟨h, hh⟩ : ∃ h : Qbar, ⁅h, (g i₀)⁻¹ * g i₁⁆ ≠ 1 := by
          by_contra hall; push Not at hall
          exact hnotZ (Subgroup.mem_center_iff.mpr fun h ↦
            commutatorElement_eq_one_iff_mul_comm.mp (hall h))
        let zfun : (Qbar ⧸ Subgroup.center Qbar) → Subgroup.center Qbar :=
          fun i ↦ ⟨⁅h, g i⁆, hcomm_mem h (g i)⟩
        have hz_ne : zfun i₁ ≠ zfun i₀ := fun heq ↦ hh <| by
          have h1 : ⁅h, g i₁⁆ = ⁅h, g i₀⁆ := congrArg Subtype.val heq
          have hinv : ⁅h, (g i₀)⁻¹⁆ = ⁅h, g i₀⁆⁻¹ := by
            have hprod : ⁅h, g i₀⁆ * ⁅h, (g i₀)⁻¹⁆ = 1 := by
              rw [← commutatorElement_mul_right_of_commutator_le_center hcomm_le,
                mul_inv_cancel, commutatorElement_one_right]
            exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hprod)
          rw [commutatorElement_mul_right_of_commutator_le_center hcomm_le, hinv, h1,
            inv_mul_cancel]
        have hlam_ne : (lam (zfun i₁) : K) ≠ (lam (zfun i₀) : K) :=
          fun hEq ↦ hz_ne (hlam (Units.ext hEq))
        let s' : Finset (Qbar ⧸ Subgroup.center Qbar) := s.erase i₀
        let c' : (Qbar ⧸ Subgroup.center Qbar) → K :=
          fun i ↦ c i * ((lam (zfun i) : K) - (lam (zfun i₀) : K))
        have hconj_gi : ∀ i, σ h * σ (g i) * σ h⁻¹ = (lam (zfun i) : K) • σ (g i) := fun i ↦ by
          have hgrp : h * g i * h⁻¹ = (zfun i : Qbar) * g i := by
            change h * g i * h⁻¹ = ⁅h, g i⁆ * g i
            rw [commutatorElement_def]; group
          rw [← map_mul, ← map_mul, hgrp, map_mul, hσ_Z_eq (zfun i), smul_mul_assoc, one_mul]
        have hsum' : ∑ i ∈ s', c' i • σ (g i) = 0 := by
          have hconj_sum : σ h * (∑ i ∈ s, c i • σ (g i)) * σ h⁻¹ -
              (lam (zfun i₀) : K) • (∑ i ∈ s, c i • σ (g i)) = 0 := by
            rw [hsum, mul_zero, zero_mul, smul_zero, sub_self]
          rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum] at hconj_sum
          rw [← Finset.sum_sub_distrib] at hconj_sum
          have hterm : ∀ i ∈ s,
              σ h * (c i • σ (g i)) * σ h⁻¹ - (lam (zfun i₀) : K) • (c i • σ (g i)) =
                c' i • σ (g i) := fun i _ ↦ by
            rw [mul_smul_comm, smul_mul_assoc, hconj_gi i, smul_smul, smul_smul, ← sub_smul]
            congr 1; simp only [c']; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase s _ hi₀] at hconj_sum
          simpa [c', s'] using hconj_sum
        have hc'i₁ : c' i₁ = 0 := ih s'.card (hn ▸ Finset.card_erase_lt_of_mem hi₀) s' c' hsum' rfl
          i₁ (Finset.mem_erase.mpr ⟨hne, hi₁⟩)
        have hci₁_0 : c i₁ = 0 := (mul_eq_zero.mp hc'i₁).resolve_right (sub_ne_zero.mpr hlam_ne)
        -- Now reduce s by erasing i₁ (whose coeff is 0)
        have hsum_er : ∑ i ∈ s.erase i₁, c i • σ (g i) = 0 := by
          rw [← Finset.add_sum_erase s _ hi₁, hci₁_0, zero_smul, zero_add] at hsum; exact hsum
        exact hc₀ (ih (s.erase i₁).card (hn ▸ Finset.card_erase_lt_of_mem hi₁) (s.erase i₁) c
          hsum_er rfl i₀ (Finset.mem_erase.mpr ⟨hne.symm, hi₀⟩))
  refine ⟨hind, eq_top_iff.mpr fun f _ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Representation.asAlgebraHom_surjective_of_isIrreducible σ hσ_irr f
  have hmem_elem : ∀ x : Qbar, σ x ∈ Submodule.span K (Set.range fun i ↦ σ (g i)) := fun x ↦ by
    let i : Qbar ⧸ Subgroup.center Qbar := x
    have hdiff : x * (g i)⁻¹ ∈ Subgroup.center Qbar := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg_mk i,
        mul_inv_cancel]
    let z : Subgroup.center Qbar := ⟨x * (g i)⁻¹, hdiff⟩
    have hx_eq : x = z.1 * g i := by simp [z]
    rw [hx_eq, map_mul, hσ_Z_eq z, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine MonoidAlgebra.induction_linear a (by simp)
    (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun x c ↦ by
      rw [Representation.asAlgebraHom_single]
      exact Submodule.smul_mem _ _ (hmem_elem x))

private lemma isIrreducible_restrict_of_automorphism_extends {K Qbar M : Type*}
    [Field K] [IsAlgClosed K] [Group Qbar] [Finite Qbar]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [Nontrivial M]
    (hcomm_le : commutator Qbar ≤ Subgroup.center Qbar)
    (lam : Subgroup.center Qbar →* Kˣ) (hlam : Function.Injective lam)
    (ψ : MulAut Qbar) (hψ_Z : ∀ z ∈ Subgroup.center Qbar, ψ z = z)
    (σ : Representation K Qbar M) (T : Module.End K M)
    (hσ_Z : ∀ (z : Subgroup.center Qbar) (v : M), σ z.1 v = (lam z : K) • v)
    (hT_conj : ∀ (h : Qbar) (v : M), T (σ (ψ⁻¹ h) v) = σ h (T v))
    (hMT_irr : ∀ U : Submodule K M,
      (∀ h : Qbar, ∀ v ∈ U, σ h v ∈ U) → (∀ v ∈ U, T v ∈ U) → U = ⊥ ∨ U = ⊤) :
    σ.IsIrreducible := by
  classical
  let Zbar := Subgroup.center Qbar
  let g : (Qbar ⧸ Zbar) → Qbar := fun i ↦ Quotient.out i
  have hg_mk : ∀ i : Qbar ⧸ Zbar, (g i : Qbar ⧸ Zbar) = i := fun i ↦ Quotient.out_eq i
  obtain ⟨S₁, -, hS₁_irr⟩ := Representation.exists_isIrreducible_subrepresentation σ
  let ρ₁ : Representation K Qbar S₁.toSubmodule := S₁.toRepresentation
  have : Nontrivial S₁.toSubmodule := hS₁_irr.nontrivial
  have hρ₁_Z : ∀ (z : Zbar) (v : S₁.toSubmodule), ρ₁ z.1 v = (lam z : K) • v := fun z v ↦
    Subtype.ext (hσ_Z z v.1)
  obtain ⟨hB₁_ind, hB₁_span⟩ := basis_end_of_isIrreducible_central_scalar hcomm_le lam hlam g hg_mk
    ρ₁ hS₁_irr hρ₁_Z
  let B₁ : Module.Basis (Qbar ⧸ Zbar) K (Module.End K S₁.toSubmodule) :=
    Module.Basis.mk hB₁_ind hB₁_span.ge
  have hB₁_apply : ∀ i : Qbar ⧸ Zbar, B₁ i = ρ₁ (g i) := fun i ↦ Module.Basis.mk_apply _ _ i
  let _ : Fintype (Qbar ⧸ Zbar) := Fintype.ofFinite (Qbar ⧸ Zbar)
  have mk_algHom : ∀ (α : MulAut Qbar), (∀ z ∈ Zbar, α z = z) →
      ∃ F : Module.End K S₁.toSubmodule →ₐ[K] Module.End K S₁.toSubmodule,
        ∀ h : Qbar, F (ρ₁ h) = ρ₁ (α h) := fun α hα_Z ↦ by
    let Flin : Module.End K S₁.toSubmodule →ₗ[K] Module.End K S₁.toSubmodule :=
      B₁.constr K fun i ↦ ρ₁ (α (g i))
    have hF_B : ∀ i : Qbar ⧸ Zbar, Flin (B₁ i) = ρ₁ (α (g i)) := fun i ↦
      B₁.constr_basis K _ i
    have hF_elem : ∀ h : Qbar, Flin (ρ₁ h) = ρ₁ (α h) := fun h ↦ by
      let i : Qbar ⧸ Zbar := h
      have hdiff : h * (g i)⁻¹ ∈ Zbar := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg_mk i,
          mul_inv_cancel]
      let z : Zbar := ⟨h * (g i)⁻¹, hdiff⟩
      have hh : h = z.1 * g i := by simp [z]
      have hρz : ρ₁ z.1 = (lam z : K) • (1 : Module.End K S₁.toSubmodule) :=
        LinearMap.ext fun v ↦ hρ₁_Z z v
      rw [hh, map_mul ρ₁, hρz, smul_mul_assoc, one_mul, map_smul, ← hB₁_apply i, hF_B i,
        map_mul α, hα_Z z.1 z.2, map_mul ρ₁, hρz, smul_mul_assoc, one_mul]
    let Falg : Module.End K S₁.toSubmodule →ₐ[K] Module.End K S₁.toSubmodule :=
      AlgHom.ofLinearMap Flin
        (by rw [show (1 : Module.End K S₁.toSubmodule) = ρ₁ 1 from (map_one ρ₁).symm,
          hF_elem 1, map_one, map_one])
        (fun f₁ f₂ ↦ by
          have hf₁ : f₁ = ∑ i : Qbar ⧸ Zbar, B₁.equivFun f₁ i • B₁ i := (B₁.sum_repr f₁).symm
          have hf₂ : f₂ = ∑ j : Qbar ⧸ Zbar, B₁.equivFun f₂ j • B₁ j := (B₁.sum_repr f₂).symm
          conv_lhs => rw [hf₁, hf₂]
          conv_rhs => rw [hf₁, hf₂]
          rw [Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, map_sum, map_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, map_smul,
            smul_mul_assoc, mul_smul_comm]
          congr 2
          rw [hB₁_apply i, hB₁_apply j, ← map_mul, hF_elem, map_mul, map_mul,
            ← hF_elem (g i), ← hF_elem (g j)])
    exact ⟨Falg, hF_elem⟩
  obtain ⟨Φ_alg, hΦ_elem⟩ := mk_algHom ψ hψ_Z
  have hψinv_Z : ∀ z ∈ Zbar, ψ⁻¹ z = z := fun z hz ↦
    ψ.injective (by rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, hψ_Z z hz])
  obtain ⟨Ψ_alg, hΨ_elem⟩ := mk_algHom ψ⁻¹ hψinv_Z
  let Φ : Module.End K S₁.toSubmodule ≃ₐ[K] Module.End K S₁.toSubmodule :=
    AlgEquiv.ofAlgHom Φ_alg Ψ_alg
      (AlgHom.toLinearMap_injective <| B₁.ext fun i ↦ by
        simp [hB₁_apply i, hΨ_elem, hΦ_elem])
      (AlgHom.toLinearMap_injective <| B₁.ext fun i ↦ by
        simp [hB₁_apply i, hΦ_elem, hΨ_elem])
  obtain ⟨U₀, hU₀⟩ := exists_linearEquiv_conj_of_algEquiv_end Φ
  have hU₀_inter : ∀ (h : Qbar) (v : S₁.toSubmodule),
      U₀ (ρ₁ h v) = ρ₁ (ψ h) (U₀ v) := fun h v ↦ by
    have h1 := (hU₀ (ρ₁ h) v).symm
    change U₀ (ρ₁ h v) = Φ_alg (ρ₁ h) (U₀ v) at h1
    rwa [hΦ_elem h] at h1
  have hU₀_symm_inter : ∀ (h : Qbar) (v : S₁.toSubmodule),
      U₀.symm (ρ₁ h v) = ρ₁ (ψ⁻¹ h) (U₀.symm v) := fun h v ↦
    U₀.injective (by rw [U₀.apply_symm_apply, hU₀_inter, U₀.apply_symm_apply,
      ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply])
  let H : Submodule K (S₁.toSubmodule →ₗ[K] M) :=
    { carrier := {f | ∀ (h : Qbar) (v : S₁.toSubmodule), f (ρ₁ h v) = σ h (f v)}
      add_mem' := fun {f₁ f₂} hf₁ hf₂ h v ↦ by
        change f₁ (ρ₁ h v) + f₂ (ρ₁ h v) = σ h (f₁ v + f₂ v)
        rw [map_add, hf₁, hf₂]
      zero_mem' := fun _ _ ↦ by simp
      smul_mem' := fun c f hf h v ↦ by
        change c • f (ρ₁ h v) = σ h (c • f v)
        rw [map_smul, hf] }
  have hH_nontriv : Nontrivial H := by
    refine nontrivial_of_ne ⟨S₁.toSubmodule.subtype, fun _ _ ↦ rfl⟩ 0 fun h0 ↦ ?_
    obtain ⟨v, hv⟩ := exists_ne (0 : S₁.toSubmodule)
    exact hv (Subtype.ext (LinearMap.congr_fun (congrArg Subtype.val h0) v))
  let L : Module.End K H :=
    { toFun := fun f ↦
        ⟨T ∘ₗ f.1 ∘ₗ U₀.symm.toLinearMap, fun h v ↦ by
          change T (f.1 (U₀.symm (ρ₁ h v))) = σ h (T (f.1 (U₀.symm v)))
          rw [hU₀_symm_inter h v, f.2 (ψ⁻¹ h) (U₀.symm v), hT_conj h]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp }
  obtain ⟨ξ, hξ⟩ := Module.End.exists_eigenvalue L
  obtain ⟨f₀, hf₀_mem, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hξ
  have hf₀_eig : ∀ v : S₁.toSubmodule, T (f₀.1 (U₀.symm v)) = ξ • f₀.1 v := fun v ↦
    LinearMap.congr_fun (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hf₀_mem)) v
  have hrange_top : LinearMap.range f₀.1 = ⊤ := by
    refine (hMT_irr (LinearMap.range f₀.1) ?_ ?_).resolve_left ?_
    · rintro h _ ⟨v, rfl⟩
      exact ⟨ρ₁ h v, f₀.2 h v⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨ξ • U₀ v, ?_⟩
      rw [map_smul, ← hf₀_eig (U₀ v), U₀.symm_apply_apply]
    · intro hbot
      apply hf₀_ne
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      have hmem : f₀.1 v ∈ (⊥ : Submodule K M) := hbot ▸ LinearMap.mem_range_self f₀.1 v
      exact (Submodule.mem_bot K).mp hmem
  have hfin_le : Module.finrank K M ≤ Module.finrank K S₁.toSubmodule := by
    calc Module.finrank K M = Module.finrank K (⊤ : Submodule K M) := (finrank_top K M).symm
      _ = Module.finrank K (LinearMap.range f₀.1) := by rw [hrange_top]
      _ ≤ Module.finrank K S₁.toSubmodule := LinearMap.finrank_range_le f₀.1
  have hS₁_top : S₁.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hfin_le)
  let e : S₁.toSubmodule ≃ₗ[K] M :=
    (LinearEquiv.ofEq _ _ hS₁_top).trans Submodule.topEquiv
  exact Representation.isIrreducible_of_linearEquiv e (fun _ _ ↦ rfl) hS₁_irr

/-! ### Section 3: Non-Abelian Case and Full Aschbacher Fixed-Point Lemma -/

private lemma exists_nonzero_fixed_over_algClosed_of_minimal_nonabelian {p q r : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Q X : Type*} [Group Q] [Finite Q] [Group X] [Finite X]
    (hQ : IsPGroup q Q) (hX : Nat.card X = r) (φ : X →* MulAut Q)
    (hφ : Function.Injective φ) (hnc : ¬ IsMulCommutative Q)
    (hnot : ¬ (q = 2 ∧ Nat.IsFermatPrime r))
    (hmin : ∀ H : Subgroup Q, H ≠ ⊤ → (∀ x : X, ∀ a ∈ H, φ x a ∈ H) →
      ∀ x : X, ∀ a ∈ H, φ x a = a)
    {K W : Type*} [Field K] [IsAlgClosed K] [CharP K p] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]
    (ρ : Representation K (Q ⋊[φ] X) W) (hρ : Function.Injective ρ) :
    ∃ w : W, w ≠ 0 ∧ ∀ x : X, ρ (SemidirectProduct.inr x) w = w := by
  classical
  have hp : p.Prime := Fact.out
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x₀, hx₀_ord, hx₀_gen⟩ := exists_generator_of_prime_card hr hX
  obtain ⟨hZ_eq_Φ, hΦ_fix, hΦ_min, hΦ_fpf⟩ :=
    minimal_nonabelian_structure hq hr hqr hQ hX φ hφ hnc hmin
  let G := Q ⋊[φ] X
  have : Finite G := Finite.of_equiv (Q × X) SemidirectProduct.equivProd.symm
  have hqK : (q : K) ≠ 0 := fun h0 ↦ hpq <|
    (hq.eq_one_or_self_of_dvd p ((CharP.cast_eq_zero_iff K p q).mp h0)).resolve_left hp.ne_one
  have hrK : (r : K) ≠ 0 := fun h0 ↦ hpr <|
    (hr.eq_one_or_self_of_dvd p ((CharP.cast_eq_zero_iff K p r).mp h0)).resolve_left hp.ne_one
  have hG_ne : (Nat.card G : K) ≠ 0 := by
    obtain ⟨k, hk⟩ := hQ.exists_card_eq
    have hcardG : Nat.card G = q ^ k * r := by
      rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hk, hX]
    rw [hcardG, Nat.cast_mul, Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero k hqK) hrK
  have hcomm_ne_bot : commutator Q ≠ ⊥ := fun hbot ↦ hnc ⟨⟨fun a b ↦
    commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hbot ▸
      (_root_.commutator_def Q ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
        (Subgroup.mem_top b))))⟩⟩
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ : ∃ c ∈ commutator Q, c ≠ 1 := by
    by_contra hall; push Not at hall
    exact hcomm_ne_bot (le_bot_iff.mp fun c hc ↦ Subgroup.mem_bot.mpr (hall c hc))
  have hc₀_act : ρ (SemidirectProduct.inl c₀) ≠ 1 := fun h1 ↦ hc₀_ne <|
    SemidirectProduct.inl_injective (hρ (h1.trans (map_one ρ).symm))
  obtain ⟨S, hS_irr, hS_c₀⟩ := exists_isIrreducible_subrep_ne_one hG_ne
    (Module.finrank K W) ρ (SemidirectProduct.inl c₀) rfl hc₀_act
  let ρS := S.toRepresentation
  have : Nontrivial S.toSubmodule := hS_irr.nontrivial
  let N₀ : Subgroup Q := (ρS.comp SemidirectProduct.inl).ker
  have hN₀_inv : ∀ x : X, ∀ a ∈ N₀, φ x a ∈ N₀ := fun x a ha ↦ by
    change ρS (SemidirectProduct.inl (φ x a)) = 1
    rw [← semidirect_conj_inl, map_mul, map_mul,
      show ρS (SemidirectProduct.inl a) = 1 from ha, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have hc₀_not_N₀ : c₀ ∉ N₀ := hS_c₀
  have hN₀_le_Φ : N₀ ≤ frattini Q := by
    have hsup_inv : ∀ x : X, ∀ a ∈ N₀ ⊔ frattini Q, φ x a ∈ N₀ ⊔ frattini Q := fun x ↦
      (sup_le (fun b hb ↦ Subgroup.mem_sup_left (hN₀_inv x b hb))
        (fun b hb ↦ Subgroup.mem_sup_right <| by
          change φ x b ∈ frattini Q
          rw [hΦ_fix x b hb]
          exact hb) : N₀ ⊔ frattini Q ≤ (N₀ ⊔ frattini Q).comap (φ x).toMonoidHom)
    rcases hΦ_min (N₀ ⊔ frattini Q) le_sup_right hsup_inv with hle | htop
    · exact hle ▸ le_sup_left
    · exact (hc₀_not_N₀ ((frattini_nongenerating htop).symm ▸ Subgroup.mem_top c₀)).elim
  let Qbar := Q ⧸ N₀
  let mk : Q →* Qbar := QuotientGroup.mk' N₀
  let ρS_Qbar : Representation K Qbar S.toSubmodule :=
    QuotientGroup.lift N₀ (ρS.comp SemidirectProduct.inl) (fun _ ha ↦ ha)
  have hρS_Qbar_mk : ∀ a : Q, ρS_Qbar (mk a) = ρS (SemidirectProduct.inl a) := fun _ ↦ rfl
  have hρS_Qbar_inj : Function.Injective ρS_Qbar := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    exact (QuotientGroup.eq_one_iff a).mpr hg
  have hN₀_map_eq : ∀ x : X, N₀.map (φ x).toMonoidHom = N₀ := fun x ↦ le_antisymm
    (by rintro _ ⟨a, ha, rfl⟩; exact hN₀_inv x a ha)
    (fun a ha ↦ ⟨φ x⁻¹ a, hN₀_inv x⁻¹ a ha, by
      rw [MulEquiv.coe_toMonoidHom, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, MulAut.one_apply]⟩)
  let φbar : X →* MulAut Qbar :=
    { toFun := fun x ↦ QuotientGroup.congr N₀ N₀ (φ x) (hN₀_map_eq x)
      map_one' := MulEquiv.ext fun g ↦ QuotientGroup.induction_on g fun a ↦ by simp
      map_mul' := fun x y ↦ MulEquiv.ext fun g ↦ QuotientGroup.induction_on g fun a ↦ by
        change mk (φ (x * y) a) = mk (φ x (φ y a)); simp }
  have hφbar_mk : ∀ (x : X) (a : Q), φbar x (mk a) = mk (φ x a) := fun _ _ ↦ rfl
  have hconj_Qbar : ∀ (x : X) (g : Qbar),
      ρS (SemidirectProduct.inr x) * ρS_Qbar g * ρS (SemidirectProduct.inr x⁻¹) =
        ρS_Qbar (φbar x g) := fun x g ↦
    QuotientGroup.induction_on g fun a ↦ by
      change ρS (SemidirectProduct.inr x) * ρS (SemidirectProduct.inl a) *
        ρS (SemidirectProduct.inr x⁻¹) = ρS (SemidirectProduct.inl (φ x a))
      rw [← map_mul, ← map_mul,
        show SemidirectProduct.inr (φ := φ) x⁻¹ = (SemidirectProduct.inr x)⁻¹ from
          map_inv SemidirectProduct.inr x, semidirect_conj_inl]
  let Zbar := Subgroup.center Qbar
  have hZbar_eq : Zbar = (Subgroup.center Q).map mk := by
    have hge : (Subgroup.center Q).map mk ≤ Zbar := by
      rintro _ ⟨z, hz, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
      change mk a * mk z = mk z * mk a
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz a]
    let P : Subgroup Q := Zbar.comap mk
    have hZ_le_P : frattini Q ≤ P := by
      rw [← hZ_eq_Φ]; exact fun z hz ↦ hge ⟨z, hz, rfl⟩
    have hP_inv : ∀ x : X, ∀ a ∈ P, φ x a ∈ P := fun x a ha ↦ by
      change mk (φ x a) ∈ Zbar
      rw [← hφbar_mk x a, Subgroup.mem_center_iff]
      intro g
      calc g * φbar x (mk a) = φbar x ((φbar x).symm g * mk a) := by simp
        _ = φbar x (mk a * (φbar x).symm g) := by rw [Subgroup.mem_center_iff.mp ha]
        _ = φbar x (mk a) * g := by simp
    have hP_ne_top : P ≠ ⊤ := fun htop ↦ hc₀_not_N₀ <| by
      have hcommQbar_bot : commutator Qbar = ⊥ := le_bot_iff.mp <| by
        rw [_root_.commutator_def, Subgroup.commutator_le]
        intro g₁ _ g₂ _
        obtain ⟨a₁, rfl⟩ := QuotientGroup.mk_surjective g₁
        obtain ⟨a₂, rfl⟩ := QuotientGroup.mk_surjective g₂
        have ha₂P : a₂ ∈ P := htop.symm ▸ Subgroup.mem_top a₂
        have ha₂Z : mk a₂ ∈ Zbar := ha₂P
        exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp ha₂Z (mk a₁)))
      have hmkc₀ : mk c₀ = 1 := Subgroup.mem_bot.mp <| hcommQbar_bot ▸ by
        have hmap : (commutator Q).map mk = commutator Qbar := by
          rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N₀)]
        rw [← hmap]; exact ⟨c₀, hc₀_mem, rfl⟩
      exact (QuotientGroup.eq_one_iff c₀).mp hmkc₀
    have hP_eq : P = frattini Q := (hΦ_min P hZ_le_P hP_inv).resolve_right hP_ne_top
    refine le_antisymm (fun g hg ↦ ?_) hge
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    have ha : a ∈ Subgroup.center Q := hZ_eq_Φ.symm ▸ (hP_eq ▸ hg)
    exact ⟨a, ha, rfl⟩
  have hφbar_Z : ∀ (x : X), ∀ z ∈ Zbar, φbar x z = z := fun x z hz ↦ by
    rw [hZbar_eq] at hz
    rcases hz with ⟨a, ha, rfl⟩
    rw [hφbar_mk, hΦ_fix x a (hZ_eq_Φ ▸ ha)]
  have hZbar_central : ∀ (z : Zbar) (g : G) (v : S.toSubmodule),
      ρS_Qbar z.1 (ρS g v) = ρS g (ρS_Qbar z.1 v) := fun z g v ↦ by
    rw [semidirect_eq_inl_mul_inr g, map_mul, mul_apply_eq_comp]
    have hcomm_inr : ρS_Qbar z.1 * ρS (SemidirectProduct.inr g.right) =
        ρS (SemidirectProduct.inr g.right) * ρS_Qbar z.1 := by
      have h1 := hconj_Qbar g.right z.1
      rw [hφbar_Z g.right z.1 z.2] at h1
      calc ρS_Qbar z.1 * ρS (SemidirectProduct.inr g.right)
          = (ρS (SemidirectProduct.inr g.right) * ρS_Qbar z.1 *
              ρS (SemidirectProduct.inr g.right⁻¹)) * ρS (SemidirectProduct.inr g.right) := by
            rw [h1]
        _ = ρS (SemidirectProduct.inr g.right) * ρS_Qbar z.1 := by
            rw [mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, mul_one]
    have hcomm_inl : ρS_Qbar z.1 * ρS (SemidirectProduct.inl g.left) =
        ρS (SemidirectProduct.inl g.left) * ρS_Qbar z.1 := by
      rw [← hρS_Qbar_mk, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2]
    calc ρS_Qbar z.1 (ρS (SemidirectProduct.inl g.left) (ρS (SemidirectProduct.inr g.right) v))
        = (ρS_Qbar z.1 * ρS (SemidirectProduct.inl g.left))
            (ρS (SemidirectProduct.inr g.right) v) := rfl
      _ = ρS (SemidirectProduct.inl g.left)
            ((ρS_Qbar z.1 * ρS (SemidirectProduct.inr g.right)) v) := by
          rw [hcomm_inl]; rfl
      _ = ρS (SemidirectProduct.inl g.left)
            (ρS (SemidirectProduct.inr g.right) (ρS_Qbar z.1 v)) := by
          rw [hcomm_inr]; rfl
  choose c_Z hc_Z using fun z : Zbar ↦
    hS_irr.exists_forall_apply_eq_smul (ρS_Qbar z.1) (hZbar_central z)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : S.toSubmodule)
  have hc_Z_ne : ∀ z : Zbar, c_Z z ≠ 0 := fun z h0 ↦ hv₀ <| by
    have h1 : ρS_Qbar z.1 v₀ = 0 := by rw [hc_Z z v₀, h0, zero_smul]
    have h2 := congrArg (ρS_Qbar z.1⁻¹) h1
    simpa [← mul_apply_eq_comp, ← map_mul] using h2
  let lam : Zbar →* Kˣ :=
    { toFun := fun z ↦ Units.mk0 (c_Z z) (hc_Z_ne z)
      map_one' := Units.ext <| smul_left_injective K hv₀ (by
        change c_Z 1 • v₀ = (1 : K) • v₀; rw [← hc_Z 1 v₀, Subgroup.coe_one, map_one, one_smul];
        rfl)
      map_mul' := fun z₁ z₂ ↦ Units.ext <| smul_left_injective K hv₀ (by
        change c_Z (z₁ * z₂) • v₀ = (c_Z z₁ * c_Z z₂) • v₀
        calc c_Z (z₁ * z₂) • v₀ = ρS_Qbar z₁.1 (ρS_Qbar z₂.1 v₀) := by
              rw [← hc_Z (z₁ * z₂) v₀, Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
          _ = (c_Z z₁ * c_Z z₂) • v₀ := by
              rw [hc_Z z₂ v₀, map_smul, hc_Z z₁ v₀, smul_smul, mul_comm]) }
  have hρS_Z : ∀ (z : Zbar) (v : S.toSubmodule), ρS_Qbar z.1 v = (lam z : K) • v := hc_Z
  have hlam_inj : Function.Injective lam := fun z₁ z₂ h ↦ Subtype.ext <| hρS_Qbar_inj <|
    LinearMap.ext fun v ↦ by rw [hρS_Z z₁ v, hρS_Z z₂ v, h]
  have hcomm_Qbar_le : commutator Qbar ≤ Zbar := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    obtain ⟨a₁, rfl⟩ := QuotientGroup.mk_surjective g₁
    obtain ⟨a₂, rfl⟩ := QuotientGroup.mk_surjective g₂
    rw [hZbar_eq]
    refine ⟨⁅a₁, a₂⁆, hZ_eq_Φ.symm ▸ hQ.commutator_le_frattini ?_, by
      simp only [commutatorElement_def, map_mul, map_inv]; rfl⟩
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a₁) (Subgroup.mem_top a₂)
  have hcomm_Qbar_ne : commutator Qbar ≠ ⊥ := fun hbot ↦ hc₀_not_N₀ <| by
    have hmap : (commutator Q).map mk = commutator Qbar := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N₀)]
    have hmem : mk c₀ ∈ (⊥ : Subgroup Qbar) := hbot ▸ hmap ▸ ⟨c₀, hc₀_mem, rfl⟩
    exact (QuotientGroup.eq_one_iff c₀).mp (Subgroup.mem_bot.mp hmem)
  have hpow_Qbar : ∀ g : Qbar, g ^ q ∈ Zbar := fun g ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    rw [hZbar_eq]
    have haq : a ^ q ∈ frattini Q :=
      (QuotientGroup.eq_one_iff (a ^ q)).mp
        (by rw [QuotientGroup.mk_pow]; exact hQ.quotient_frattini_pow_eq_one _)
    exact ⟨a ^ q, hZ_eq_Φ.symm ▸ haq, map_pow mk a q⟩
  obtain ⟨m, hm1, hcard_QbarZ⟩ := commutator_symplectic_even_finrank hq hcomm_Qbar_le
    hcomm_Qbar_ne hpow_Qbar lam hlam_inj
  let T : Module.End K S.toSubmodule := ρS (SemidirectProduct.inr x₀)
  let Tinv : Module.End K S.toSubmodule := ρS (SemidirectProduct.inr x₀⁻¹)
  have hTT : T * Tinv = 1 := by simp [T, Tinv, ← map_mul]
  have hTT' : Tinv * T = 1 := by simp [T, Tinv, ← map_mul]
  have hTr : T ^ r = 1 := by
    rw [show T ^ r = ρS (SemidirectProduct.inr (x₀ ^ r)) by simp [T, map_pow],
      ← hx₀_ord, pow_orderOf_eq_one, map_one, map_one]
  have hT_conj : ∀ (h : Qbar) (v : S.toSubmodule),
      T (ρS_Qbar ((φbar x₀)⁻¹ h) v) = ρS_Qbar h (T v) := fun h v ↦ by
    have h1 := hconj_Qbar x₀ ((φbar x₀)⁻¹ h)
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply] at h1
    have h2 : T * ρS_Qbar ((φbar x₀)⁻¹ h) = ρS_Qbar h * T := by
      calc T * ρS_Qbar ((φbar x₀)⁻¹ h)
          = (T * ρS_Qbar ((φbar x₀)⁻¹ h) * Tinv) * T := by rw [mul_assoc, hTT', mul_one]
        _ = ρS_Qbar h * T := by rw [h1]
    exact LinearMap.congr_fun h2 v
  have hMT_irr : ∀ U : Submodule K S.toSubmodule,
      (∀ h : Qbar, ∀ v ∈ U, ρS_Qbar h v ∈ U) → (∀ v ∈ U, T v ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hUQ hUT
    have hUX : ∀ (x : X) (v : S.toSubmodule), v ∈ U → ρS (SemidirectProduct.inr x) v ∈ U := by
      intro x v hv
      obtain ⟨k, rfl⟩ := hx₀_gen x
      rw [map_pow, map_pow]
      induction k with
      | zero => simpa using hv
      | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hUT _ ih
    let Usub : Subrepresentation ρS :=
      { toSubmodule := U
        apply_mem_toSubmodule := fun g v hv ↦ by
          rw [semidirect_eq_inl_mul_inr g, map_mul, mul_apply_eq_comp]
          exact hUQ (mk g.left) _ (hUX g.right v hv) }
    rcases hS_irr.eq_bot_or_eq_top Usub with hbot | htop
    · exact Or.inl (congrArg Subrepresentation.toSubmodule hbot)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule htop)
  have hρS_Qbar_irr : ρS_Qbar.IsIrreducible :=
    isIrreducible_restrict_of_automorphism_extends hcomm_Qbar_le lam hlam_inj (φbar x₀)
      (hφbar_Z x₀) ρS_Qbar T hρS_Z hT_conj hMT_irr
  let g : (Qbar ⧸ Zbar) → Qbar := fun i ↦ if i = 1 then 1 else Quotient.out i
  have hg1 : g 1 = 1 := by simp [g]
  have hg_mk : ∀ i : Qbar ⧸ Zbar, (g i : Qbar ⧸ Zbar) = i := fun i ↦ by
    by_cases h : i = 1
    · subst h; simp [g]
    · simp [g, h, Quotient.out_eq]
  obtain ⟨hB_ind, hB_span⟩ := basis_end_of_isIrreducible_central_scalar hcomm_Qbar_le lam hlam_inj
    g hg_mk ρS_Qbar hρS_Qbar_irr hρS_Z
  let B : Module.Basis (Qbar ⧸ Zbar) K (Module.End K S.toSubmodule) :=
    Module.Basis.mk hB_ind hB_span.ge
  have hB_apply : ∀ i : Qbar ⧸ Zbar, B i = ρS_Qbar (g i) := fun i ↦ Module.Basis.mk_apply _ _ i
  let _ : Fintype (Qbar ⧸ Zbar) := Fintype.ofFinite (Qbar ⧸ Zbar)
  have hcard_I : Fintype.card (Qbar ⧸ Zbar) = (q ^ m) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hcard_QbarZ, ← pow_mul, mul_comm]
  have hdim_S : Module.finrank K S.toSubmodule = q ^ m := by
    have hsq : (Module.finrank K S.toSubmodule) ^ 2 = (q ^ m) ^ 2 := by
      rw [← hcard_I, ← Module.finrank_eq_card_basis B, Module.finrank_linearMap, sq]
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  let α_aut : MulAut (Qbar ⧸ Zbar) := MulAut.mapQuotient Zbar (φbar x₀)
  let α : Equiv.Perm (Qbar ⧸ Zbar) := α_aut.toEquiv
  have hα1 : α 1 = 1 := map_one α_aut
  have hαr : α ^ r = 1 := Equiv.ext fun i ↦ by
    have hpow_aut : α_aut ^ r = 1 := by
      rw [← map_pow, ← map_pow, ← hx₀_ord, pow_orderOf_eq_one, map_one, map_one]
    have hpow_coe : ∀ n : ℕ, (α ^ n) i = (α_aut ^ n) i := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, MulAut.mul_apply, ih]; rfl
    rw [hpow_coe, hpow_aut]; rfl
  have hα_free : ∀ i : Qbar ⧸ Zbar, i ≠ 1 → α i ≠ i := fun i hi hfix ↦ hi <| by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective i
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
    change MulAut.mapQuotient Zbar (φbar x₀) (mk a : Qbar ⧸ Zbar) = (mk a : Qbar ⧸ Zbar) at hfix
    rw [MulAut.mapQuotient_mk, hφbar_mk, QuotientGroup.eq] at hfix
    have hmem : mk ((φ x₀ a)⁻¹ * a) ∈ Zbar := by simpa [map_mul, map_inv] using hfix
    rw [hZbar_eq] at hmem
    rcases hmem with ⟨z, hz, hz_eq⟩
    have hdiff_N₀ : ((φ x₀ a)⁻¹ * a)⁻¹ * z ∈ N₀ := (QuotientGroup.eq).mp hz_eq.symm
    have hdiff_Φ : (φ x₀ a)⁻¹ * a ∈ frattini Q := by
      have hzΦ : z ∈ frattini Q := hZ_eq_Φ ▸ hz
      have hprod : ((φ x₀ a)⁻¹ * a)⁻¹ * z ∈ frattini Q := hN₀_le_Φ hdiff_N₀
      have hinv : ((φ x₀ a)⁻¹ * a)⁻¹ ∈ frattini Q := by
        have := (frattini Q).mul_mem hprod ((frattini Q).inv_mem hzΦ)
        simpa [mul_assoc] using this
      exact (frattini Q).inv_mem_iff.mp hinv
    have hfixΦ : MulAut.mapQuotient (frattini Q) (φ x₀) (a : Q ⧸ frattini Q) =
        (a : Q ⧸ frattini Q) := by
      rw [MulAut.mapQuotient_mk, QuotientGroup.eq]; exact hdiff_Φ
    have haΦ : a ∈ frattini Q := (QuotientGroup.eq_one_iff a).mp (hΦ_fpf x₀ hx₀_ord _ hfixΦ)
    rw [QuotientGroup.eq_one_iff, hZbar_eq]
    exact ⟨a, hZ_eq_Φ.symm ▸ haΦ, rfl⟩
  have hB1 : T * B 1 * Tinv = B 1 := by
    rw [hB_apply 1, hg1, map_one, mul_one, hTT]
  have hB_mono : ∀ i : Qbar ⧸ Zbar, ∃ c : Kˣ, T * B i * Tinv = (c : K) • B (α i) := fun i ↦ by
    rw [hB_apply i, hB_apply (α i), hconj_Qbar x₀ (g i)]
    have hmk_eq : (φbar x₀ (g i) : Qbar ⧸ Zbar) = (g (α i) : Qbar ⧸ Zbar) := by
      rw [hg_mk (α i), ← MulAut.mapQuotient_mk Zbar (φbar x₀) (g i), hg_mk i]; rfl
    have hdiff : φbar x₀ (g i) * (g (α i))⁻¹ ∈ Zbar := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk_eq,
        mul_inv_cancel]
    let z : Zbar := ⟨φbar x₀ (g i) * (g (α i))⁻¹, hdiff⟩
    refine ⟨lam z, ?_⟩
    rw [show φbar x₀ (g i) = z.1 * g (α i) by simp [z], map_mul]
    exact LinearMap.ext fun v ↦ hρS_Z z (ρS_Qbar (g (α i)) v)
  have hmon := r_mul_finrank_endCentralizer_of_monomial_basis hr (1 : Qbar ⧸ Zbar) α hα1 hαr
    hα_free B T Tinv hTT hTT' hTr hB1 hB_mono
  obtain ⟨a, ha0, hasum, hasq⟩ := finrank_endCentralizer_eq_sum_sq_eigenspaces hr hrK T hTr
  rw [hdim_S] at hasum
  have hr_sq : r * ∑ i : Fin r, (a i) ^ 2 = (q ^ m) ^ 2 + r - 1 := by
    rw [hasq, hmon, hcard_I]
  have ha0_ne : a ⟨0, hr.pos⟩ ≠ 0 :=
    fin_zero_val_ne_zero_of_sum_sq hq hr hm1 hnot hasum hr_sq
  have heig_ne : T.eigenspace 1 ≠ ⊥ := fun hbot ↦ ha0_ne (by rw [ha0, hbot, finrank_bot])
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig_ne
  have hw_fix0 : T w = w := by simpa using Module.End.mem_eigenspace_iff.mp hw_mem
  refine ⟨w.1, Subtype.coe_ne_coe.mpr hw_ne, fun x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hx₀_gen x
  have hpow : ρS (SemidirectProduct.inr (x₀ ^ k)) w = w := by
    rw [map_pow, map_pow]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hw_fix0]
  exact congrArg Subtype.val hpow

private lemma exists_nonzero_fixed_over_algClosed {p q r : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Q X : Type*} [Group Q] [Finite Q] [Group X] [Finite X]
    (hQ : IsPGroup q Q) (hX : Nat.card X = r) (φ : X →* MulAut Q)
    (hφ : Function.Injective φ)
    (hFermat : q = 2 ∧ Nat.IsFermatPrime r → IsMulCommutative Q)
    {K W : Type*} [Field K] [IsAlgClosed K] [CharP K p] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]
    (ρ : Representation K (Q ⋊[φ] X) W) (hρ : Function.Injective ρ) :
    ∃ w : W, w ≠ 0 ∧ ∀ x : X, ρ (SemidirectProduct.inr x) w = w := by
  let P : Set (Subgroup Q) :=
    {H : Subgroup Q | (∀ x : X, ∀ a ∈ H, φ x a ∈ H) ∧ ∃ x : X, ∃ a ∈ H, φ x a ≠ a}
  have hP_nonempty : P.Nonempty := by
    obtain ⟨x₀, hx₀_ord, _⟩ := exists_generator_of_prime_card hr hX
    have hx₀_ne : x₀ ≠ 1 := fun h ↦ hr.ne_one (by rw [← hx₀_ord, h, orderOf_one])
    have hφx₀ : φ x₀ ≠ 1 := fun h ↦ hx₀_ne (hφ (h.trans (map_one φ).symm))
    obtain ⟨a, ha⟩ : ∃ a : Q, φ x₀ a ≠ a := by
      by_contra h; push Not at h; exact hφx₀ (MulEquiv.ext h)
    exact ⟨⊤, fun _ _ _ ↦ Subgroup.mem_top _, x₀, a, Subgroup.mem_top a, ha⟩
  obtain ⟨Q₀, hQ₀_mem, hQ₀_min⟩ := Set.Finite.exists_minimal (Set.toFinite P) hP_nonempty
  obtain ⟨hQ₀_inv, x_wit, a_wit, ha_wit, hact_wit⟩ := hQ₀_mem
  let φ₀ : X →* MulAut Q₀ :=
    { toFun := fun x ↦
        { toFun := fun a ↦ ⟨φ x a.1, hQ₀_inv x a.1 a.2⟩
          invFun := fun a ↦ ⟨φ x⁻¹ a.1, hQ₀_inv x⁻¹ a.1 a.2⟩
          left_inv := fun a ↦ Subtype.ext <| by
            dsimp only
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
          right_inv := fun a ↦ Subtype.ext <| by
            dsimp only
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
          map_mul' := fun a b ↦ Subtype.ext (map_mul (φ x) a.1 b.1) }
      map_one' := MulEquiv.ext fun a ↦ Subtype.ext (by simp)
      map_mul' := fun x y ↦ MulEquiv.ext fun a ↦ Subtype.ext (by simp) }
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hr.eq_one_or_self_of_dvd _ (hX ▸ Subgroup.card_subgroup_dvd_card φ₀.ker) with h1 | hEq
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have htop : φ₀.ker = ⊤ := Subgroup.eq_top_of_card_eq _ (hEq.trans hX.symm)
      have h1 : φ₀ x_wit = 1 := MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top x_wit)
      exact hact_wit (congrArg (fun f : MulAut Q₀ ↦ (f ⟨a_wit, ha_wit⟩ : Q)) h1)
  let ι : Q₀ ⋊[φ₀] X →* Q ⋊[φ] X :=
    SemidirectProduct.lift
      (SemidirectProduct.inl.comp Q₀.subtype)
      SemidirectProduct.inr
      (fun x ↦ MonoidHom.ext fun a ↦ by simp [semidirect_conj_inl, φ₀])
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hg_eq : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
      ext <;> simp
    rw [hg_eq, map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr] at hg
    have hleft : g.left.1 = 1 := by
      simpa using congrArg SemidirectProduct.left hg
    have hright : g.right = 1 := by
      simpa using congrArg SemidirectProduct.right hg
    ext
    · exact hleft
    · exact hright
  let ρ₀ : Representation K (Q₀ ⋊[φ₀] X) W := ρ.comp ι
  have hρ₀_inj : Function.Injective ρ₀ := hρ.comp hι_inj
  have hQ₀_p : IsPGroup q Q₀ := hQ.to_subgroup Q₀
  by_cases hcomm : IsMulCommutative Q₀
  · simpa [ρ₀, ι] using
      exists_nonzero_fixed_over_algClosed_of_abelian hq hr hpq hQ₀_p hX φ₀ hφ₀_inj ρ₀ hρ₀_inj
  · have hnot : ¬ (q = 2 ∧ Nat.IsFermatPrime r) := fun h ↦
      have := hFermat h
      hcomm ⟨⟨fun a b ↦ Subtype.ext (mul_comm' a.1 b.1)⟩⟩
    have hmin₀ : ∀ H : Subgroup Q₀, H ≠ ⊤ → (∀ x : X, ∀ a ∈ H, φ₀ x a ∈ H) →
        ∀ x : X, ∀ a ∈ H, φ₀ x a = a := by
      intro H hH_ne hH_inv
      by_contra hact
      push Not at hact
      obtain ⟨x, a, ha, hne⟩ := hact
      let H' : Subgroup Q := H.map Q₀.subtype
      have hH'_le : H' ≤ Q₀ := by rintro _ ⟨b, -, rfl⟩; exact b.2
      have hH'_P : H' ∈ P :=
        ⟨fun y _ hb ↦ by
          rcases hb with ⟨b, hb, rfl⟩
          exact ⟨φ₀ y b, hH_inv y b hb, rfl⟩,
         x, a.1, ⟨a, ha, rfl⟩, fun heq ↦ hne (Subtype.ext heq)⟩
      have hQ₀_le : Q₀ ≤ H' := hQ₀_min hH'_P hH'_le
      exact hH_ne (eq_top_iff.mpr fun b _ ↦ by
        rcases hQ₀_le b.2 with ⟨c, hc, hcb⟩
        exact Subtype.ext hcb ▸ hc)
    simpa [ρ₀, ι] using exists_nonzero_fixed_over_algClosed_of_minimal_nonabelian hq hr hpq hpr hqr
      hQ₀_p hX φ₀ hφ₀_inj hcomm hnot hmin₀ ρ₀ hρ₀_inj

/-- **Aschbacher's fixed-point lemma**: if $p, q, r$ are distinct primes, $X$ is a group of order
$r$ acting faithfully on a finite $q$-group $Q$ which is abelian whenever $q = 2$ and $r$ is a
Fermat prime, and $V$ is a faithful $\mathrm{GF}(p)[Q \rtimes X]$-module, then $C_V(X) \ne 0$. -/
theorem aschbacher_exists_nonzero_fixed {p q r : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Q X : Type*} [Group Q] [Finite Q] [Group X] [Finite X]
    (hQ : IsPGroup q Q) (hX : Nat.card X = r) (φ : X →* MulAut Q)
    (hφ : Function.Injective φ)
    (hFermat : q = 2 ∧ Nat.IsFermatPrime r → IsMulCommutative Q)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) (Q ⋊[φ] X) V) (hρ : Function.Injective ρ) :
    ∃ v : V, v ≠ 0 ∧ ∀ x : X, ρ (SemidirectProduct.inr x) v = v := by
  obtain ⟨d, ρK, hρK_inj, hback⟩ := exists_faithful_algebraicClosure_rep hr hX φ ρ hρ
  exact hback (exists_nonzero_fixed_over_algClosed hq hr hpq hpr hqr hQ hX φ hφ hFermat ρK hρK_inj)

/-! ### Section 4: Subgroup Bridge -/

/-- **Subgroup formulation of Aschbacher's fixed-point lemma**: inside a finite group $G$, if
$p, q, r$ are distinct primes, $N \trianglelefteq G$ is an elementary abelian $p$-subgroup, $Q$
is a $q$-subgroup normalized but not centralized by a subgroup $X$ of order $r$, $Q \sqcup X$
acts faithfully on $N$ by conjugation, and $Q$ is abelian whenever $q = 2$ and $r$ is a Fermat
prime, then $C_N(X) \ne 1$. -/
theorem aschbacher_subgroup_exists_centralizer_ne_bot {G : Type*} [Group G] [Finite G]
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {N Q X : Subgroup G} [N.Normal] (hN : N.IsElemAbelian p)
    (hQ : IsPGroup q Q) (hX : Nat.card X = r)
    (hXnorm : X ≤ Subgroup.normalizer (Q : Set G))
    (hXfaith : ¬ (X ≤ Subgroup.centralizer (Q : Set G)))
    (hQXfaith : (Q ⊔ X) ⊓ Subgroup.centralizer (N : Set G) = ⊥)
    (hFermat : q = 2 ∧ Nat.IsFermatPrime r → IsMulCommutative Q) :
    ∃ n ∈ N, n ≠ 1 ∧ ∀ x ∈ X, Commute x n := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hQX_inf : Q ⊓ X = ⊥ := by
    obtain ⟨k, hk⟩ := hQ.exists_card_eq
    have hd1 : Nat.card ↥(Q ⊓ X) ∣ q ^ k :=
      hk ▸ Subgroup.card_dvd_of_le (inf_le_left : Q ⊓ X ≤ Q)
    have hd2 : Nat.card ↥(Q ⊓ X) ∣ r :=
      hX ▸ Subgroup.card_dvd_of_le (inf_le_right : Q ⊓ X ≤ X)
    have hcop : Nat.Coprime (q ^ k) r :=
      ((hq.coprime_iff_not_dvd).mpr fun hd ↦
        hqr ((hr.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)).pow_left k
    exact Subgroup.eq_bot_of_card_eq _ (Nat.eq_one_of_dvd_coprimes hcop hd1 hd2)
  have hconj_Q : ∀ (x : X) (a : Q), x.1 * a.1 * x.1⁻¹ ∈ Q := fun x a ↦
    (Subgroup.mem_normalizer_iff.mp (hXnorm x.2) a.1).mp a.2
  have hconj_Q_inv : ∀ (x : X) (a : Q), x.1⁻¹ * a.1 * x.1 ∈ Q := fun x a ↦ by
    simpa using hconj_Q x⁻¹ a
  let φ : X →* MulAut Q :=
    { toFun := fun x ↦
        { toFun := fun a ↦ ⟨x.1 * a.1 * x.1⁻¹, hconj_Q x a⟩
          invFun := fun a ↦ ⟨x.1⁻¹ * a.1 * x.1, hconj_Q_inv x a⟩
          left_inv := fun a ↦ Subtype.ext (by dsimp only; group)
          right_inv := fun a ↦ Subtype.ext (by dsimp only; group)
          map_mul' := fun a b ↦ Subtype.ext (by
            change x.1 * (a.1 * b.1) * x.1⁻¹ = (x.1 * a.1 * x.1⁻¹) * (x.1 * b.1 * x.1⁻¹)
            group) }
      map_one' := MulEquiv.ext fun a ↦ Subtype.ext (by simp)
      map_mul' := fun x y ↦ MulEquiv.ext fun a ↦ Subtype.ext (by simp [mul_assoc]) }
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hr.eq_one_or_self_of_dvd _ (hX ▸ Subgroup.card_subgroup_dvd_card φ.ker) with h1 | hEq
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have htop : φ.ker = ⊤ := Subgroup.eq_top_of_card_eq _ (hEq.trans hX.symm)
      refine hXfaith fun x hx a ha ↦ ?_
      have h1 : φ ⟨x, hx⟩ = 1 := MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top (⟨x, hx⟩ : X))
      have h2 : x * a * x⁻¹ = a := congrArg (fun f : MulAut Q ↦ (f ⟨a, ha⟩ : G)) h1
      calc a * x = (x * a * x⁻¹) * x := by rw [h2]
        _ = x * a := by group
  let ψ : Q ⋊[φ] X →* G :=
    SemidirectProduct.lift Q.subtype X.subtype (fun x ↦ MonoidHom.ext fun a ↦ by
      simp [φ, MulAut.conj_apply])
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hg_eq : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
      ext <;> simp
    rw [hg_eq, map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr] at hg
    have hxQ : g.right.1 ∈ Q := by
      have : g.right.1 = g.left.1⁻¹ := eq_inv_of_mul_eq_one_right hg
      rw [this]; exact Q.inv_mem g.left.2
    have hx1 : g.right.1 = 1 := Subgroup.mem_bot.mp (hQX_inf ▸ ⟨hxQ, g.right.2⟩)
    have ha1 : g.left.1 = 1 := by simpa [hx1] using hg
    ext
    · exact ha1
    · exact hx1
  have hψ_mem : ∀ g : Q ⋊[φ] X, ψ g ∈ Q ⊔ X := fun g ↦ by
    have hg_eq : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
      ext <;> simp
    rw [hg_eq, map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left g.left.2) (Subgroup.mem_sup_right g.right.2)
  let _ : CommGroup N := hN.commGroup
  let _ : Module (ZMod p) (Additive N) := hN.moduleZMod
  let conjN : (Q ⋊[φ] X) →* MulAut N :=
    { toFun := fun g ↦
        { toFun := fun n ↦ ⟨ψ g * n.1 * (ψ g)⁻¹, ‹N.Normal›.conj_mem _ n.2 _⟩
          invFun := fun n ↦ ⟨(ψ g)⁻¹ * n.1 * ψ g, by
            simpa using ‹N.Normal›.conj_mem _ n.2 (ψ g)⁻¹⟩
          left_inv := fun n ↦ Subtype.ext (by dsimp only; group)
          right_inv := fun n ↦ Subtype.ext (by dsimp only; group)
          map_mul' := fun a b ↦ Subtype.ext (by
            change ψ g * (a.1 * b.1) * (ψ g)⁻¹ =
              (ψ g * a.1 * (ψ g)⁻¹) * (ψ g * b.1 * (ψ g)⁻¹)
            group) }
      map_one' := MulEquiv.ext fun n ↦ Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ MulEquiv.ext fun n ↦ Subtype.ext (by simp [map_mul, mul_assoc]) }
  let ρ : Representation (ZMod p) (Q ⋊[φ] X) (Additive N) :=
    { toFun := fun g ↦ (conjN g).toMonoidHom.toZModLinearMap p
      map_one' := by ext n; simp [conjN, MonoidHom.toZModLinearMap_apply]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun n ↦ Additive.toMul.injective <| Subtype.ext <| by
        change ψ (g₁ * g₂) * (Additive.toMul n : N).1 * (ψ (g₁ * g₂))⁻¹ =
          ψ g₁ * (ψ g₂ * (Additive.toMul n : N).1 * (ψ g₂)⁻¹) * (ψ g₁)⁻¹
        rw [map_mul]; group }
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hcent : ψ g ∈ Subgroup.centralizer (N : Set G) := fun n hn ↦ by
      have h1 := LinearMap.congr_fun hg (Additive.ofMul ⟨n, hn⟩)
      have h2 := congrArg (fun u : Additive N ↦ ((Additive.toMul u : N) : G)) h1
      change ψ g * n * (ψ g)⁻¹ = n at h2
      calc n * ψ g = (ψ g * n * (ψ g)⁻¹) * ψ g := by rw [h2]
        _ = ψ g * n := by group
    have hψ1 : ψ g = 1 := Subgroup.mem_bot.mp (hQXfaith ▸ ⟨hψ_mem g, hcent⟩)
    exact hψ_inj (hψ1.trans (map_one ψ).symm)
  obtain ⟨v, hv0, hv_fix⟩ :=
    aschbacher_exists_nonzero_fixed hq hr hpq hpr hqr hQ hX φ hφ_inj hFermat ρ hρ_inj
  let n : N := Additive.toMul v
  refine ⟨n.1, n.2, fun h1 ↦ hv0 (Additive.toMul.injective (Subtype.ext h1)), fun x hx ↦ ?_⟩
  have hfix := congrArg (fun u : Additive N ↦ ((Additive.toMul u : N) : G)) (hv_fix ⟨x, hx⟩)
  have hfix' : x * n.1 * x⁻¹ = n.1 := by
    simpa [ρ, conjN, ψ, n, MonoidHom.toZModLinearMap_apply] using hfix
  exact mul_inv_eq_iff_eq_mul.mp hfix'

end Papers.arxiv_2411_19837

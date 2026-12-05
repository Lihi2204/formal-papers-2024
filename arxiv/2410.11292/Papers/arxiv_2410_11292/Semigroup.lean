module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.AffineMonoid.Basic
public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Basic
public import PaperLib.GroupTheory.Semigroup.EnvelopingGroup
public import PaperLib.GroupTheory.Semigroup.Monogenic
public import Papers.arxiv_2410_11292.ConfigConnectivity
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Semigroup Associated with an Interaction and Semigroup Reduction

Section 3 (`main.tex:388-664`) of Hidetada Wachi, *Decision problem on interactions*
(`arXiv:2410.11292v1`): `IsPowerCancellative`, `isPowerCancellative_iff_envelopingGroup_torsionFree`
(`main.tex:658`), `prop_embedding` (`prop:embedding`), `interactionSemigroup` and `interactionLen`,
`commutative_interactionSemigroup_iff` (`lem:commuatative-and-exchangeable`),
`mapPhiEquivSemigroupHom` (`lem:isom-of-vector-space`), `configElem_surjective`
(`lem:inter-to-semig-surj`), `configDigraph_toWCC_eq_iff_configElem_eq` (`lem:path-and-equation`),
and `isIrreduciblyQuantified_iff_cancel_and_powerCancel` (`thm:ccpcs-is-irred-q`).
-/

@[expose] public section
namespace Papers.arxiv_2410_11292
open Finset Function Relation

/-! ### 1. Power-Cancellative Semigroups, Enveloping Groups, and Embedding into `ℕ^d` -/

/-- A semigroup `M` is power-cancellative if `a ^ n = b ^ n → a = b` (`main.tex:393`). -/
def IsPowerCancellative (M : Type*) [Semigroup M] : Prop :=
  ∀ (a b : M) (n : ℕ+), Semigroup.ppow a n = Semigroup.ppow b n → a = b
/-- Unfolding characterization of `IsPowerCancellative`. -/
@[simp, grind =] lemma isPowerCancellative_iff {M : Type*} [Semigroup M] :
    IsPowerCancellative M ↔
      ∀ (a b : M) (n : ℕ+), Semigroup.ppow a n = Semigroup.ppow b n → a = b := Iff.rfl

private lemma withOne_isCancelMul {M : Type*} [CommSemigroup M] [IsCancelMul M]
    (hno_id : ¬ ∃ e : M, ∀ a : M, e * a = a ∧ a * e = a) : IsCancelMul (WithOne M) := by
  have hno (x z : M) (hxz : x * z = x) : False := hno_id ⟨z, fun w ↦ by
    have hzw : z * w = w := mul_left_cancel (a := x) (by rw [← mul_assoc, hxz])
    exact ⟨hzw, (mul_comm w z).trans hzw⟩⟩
  have hleft (a b c : WithOne M) (h : a * b = a * c) : b = c := by
    cases a with
    | one => simpa only [one_mul] using h
    | coe _ =>
      cases b <;> cases c
      · rfl
      · rw [mul_one, ← WithOne.coe_mul] at h; exact (hno _ _ (WithOne.coe_inj.mp h).symm).elim
      · rw [mul_one, ← WithOne.coe_mul] at h; exact (hno _ _ (WithOne.coe_inj.mp h)).elim
      · rw [← WithOne.coe_mul, ← WithOne.coe_mul] at h
        exact congrArg WithOne.coe (mul_left_cancel (WithOne.coe_inj.mp h))
  exact { mul_left_cancel := hleft
          mul_right_cancel := fun a b c h ↦
            hleft a b c (by dsimp only at h; rwa [mul_comm b a, mul_comm c a] at h) }
private lemma envelopingGroup_of_injective {M : Type*} [CommSemigroup M] [IsCancelMul M] :
    Injective (Semigroup.EnvelopingGroup.of (S := M)) := by
  by_cases hid : ∃ e : M, ∀ a : M, e * a = a ∧ a * e = a
  · obtain ⟨e, he⟩ := hid; let cm : CommMonoid M :=
      { ‹CommSemigroup M› with one := e, one_mul := fun a ↦ (he a).1, mul_one := fun a ↦ (he a).2 }
    intro a b hab; have h1 := congrArg
      (Semigroup.EnvelopingGroup.lift (@Algebra.GrothendieckGroup.of M cm).toMulHom) hab
    simp only [Semigroup.EnvelopingGroup.lift_of] at h1
    exact @Algebra.GrothendieckGroup.of_injective M cm _ a b h1
  · let _ : IsCancelMul (WithOne M) := withOne_isCancelMul hid
    let ψ := (Algebra.GrothendieckGroup.of (M := WithOne M)).toMulHom.comp
      ⟨WithOne.coe, fun _ _ ↦ rfl⟩
    intro a b hab; have h1 := congrArg (Semigroup.EnvelopingGroup.lift ψ) hab
    simp only [ψ, Semigroup.EnvelopingGroup.lift_of, MulHom.coe_comp, comp_apply,
      MulHom.coe_mk] at h1
    exact WithOne.coe_injective (Algebra.GrothendieckGroup.of_injective h1)

/-- Grillet [CS, II, Prop 5.4] (`main.tex:658`): a cancellative commutative semigroup `M` is
power-cancellative iff `Semigroup.EnvelopingGroup M` is torsion-free. -/
theorem isPowerCancellative_iff_envelopingGroup_torsionFree {M : Type*} [CommSemigroup M]
    [IsCancelMul M] : IsPowerCancellative M ↔
      ∀ (g : Semigroup.EnvelopingGroup M) (n : ℕ), 0 < n → g ^ n = 1 → g = 1 := by
  let _ : CommGroup (Semigroup.EnvelopingGroup M) := Semigroup.EnvelopingGroup.commGroup
  refine ⟨fun hpc g n hn hgn ↦ ?_, fun htf a b n hab ↦ ?_⟩
  · by_cases hne : Nonempty M
    · obtain ⟨a, b, rfl⟩ : ∃ a b : M,
          g = Semigroup.EnvelopingGroup.of a * (Semigroup.EnvelopingGroup.of b)⁻¹ :=
        Semigroup.EnvelopingGroup.mem_of_forall_of_mem
          { carrier := {x | ∃ a b : M,
              x = Semigroup.EnvelopingGroup.of a * (Semigroup.EnvelopingGroup.of b)⁻¹}
            one_mem' := let m₀ := Classical.arbitrary M; ⟨m₀, m₀, (mul_inv_cancel _).symm⟩
            mul_mem' := fun ⟨a, b, hx⟩ ⟨c, d, hy⟩ ↦
              ⟨a * c, b * d, by rw [hx, hy, map_mul, map_mul, mul_inv]; ac_rfl⟩
            inv_mem' := fun ⟨a, b, hx⟩ ↦ ⟨b, a, by rw [hx, mul_inv, inv_inv, mul_comm]⟩ }
          (fun x ↦ ⟨x * x, x, by rw [map_mul, mul_inv_cancel_right]⟩) g
      rw [← div_eq_mul_inv, div_pow, div_eq_one] at hgn; let np : ℕ+ := ⟨n, hn⟩
      have hppow : Semigroup.EnvelopingGroup.of (Semigroup.ppow a np) =
          Semigroup.EnvelopingGroup.of (Semigroup.ppow b np) := by
        rwa [Semigroup.map_ppow, Semigroup.map_ppow, Semigroup.ppow_eq_pow, Semigroup.ppow_eq_pow]
      rw [hpc a b np (envelopingGroup_of_injective hppow), mul_inv_cancel]
    · have htop := Semigroup.EnvelopingGroup.closure_range_of M
      rw [Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hne), Subgroup.closure_empty] at htop
      exact Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top g)
  · have hdiv : (Semigroup.EnvelopingGroup.of a / Semigroup.EnvelopingGroup.of b) ^ (n : ℕ) = 1 :=
      by rw [div_pow, ← Semigroup.ppow_eq_pow, ← Semigroup.ppow_eq_pow, ← Semigroup.map_ppow,
        ← Semigroup.map_ppow, hab, div_self']
    exact envelopingGroup_of_injective (div_eq_one.mp (htf _ (n : ℕ) n.pos hdiv))

private lemma exists_pos_nat_mul_rat_int {α : Type*} (S : Finset α) (q : α → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ a ∈ S, ∃ z : ℤ, (D : ℚ) * q a = z := by
  refine ⟨∏ a ∈ S, (q a).den, Finset.prod_pos fun a _ ↦ (q a).den_pos, fun a ha ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x ↦ (q x).den) ha; refine ⟨(q a).num * m, ?_⟩
  calc ((∏ x ∈ S, (q x).den : ℕ) : ℚ) * q a = (q a * (q a).den) * m := by rw [hm]; push_cast; ring
    _ = (((q a).num * (m : ℤ) : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; rfl

/-- `prop:embedding` (`main.tex:401-415`, Grillet [CS, II, Cor 7.4]): every finitely generated,
cancellative, power-cancellative commutative semigroup `M` with no identity embeds into
`Fin d → Multiplicative ℕ` for some `d > 0`, via `WithOne M` and `Submodule.FG.cone_dualFG`. -/
theorem prop_embedding {M : Type*} [CommSemigroup M] [IsMulFG M] [IsCancelMul M]
    (hpc : IsPowerCancellative M) (hno_id : ¬ ∃ e : M, ∀ a : M, e * a = a ∧ a * e = a) :
    ∃ (d : ℕ), 0 < d ∧ ∃ f : M →ₙ* (Fin d → Multiplicative ℕ), Injective f := by
  classical
  let _ := withOne_isCancelMul hno_id
  let _ : Monoid.FG (WithOne M) := by
    obtain ⟨S, hS⟩ := Semigroup.isMulFG_iff.mp ‹IsMulFG M›
    refine Monoid.isMulFG_iff.mpr ⟨S.image WithOne.coe, eq_top_iff.mpr fun x hx ↦ ?_⟩
    clear hx; cases x with
    | one => exact Submonoid.one_mem _
    | coe m =>
      have hm : m ∈ Subsemigroup.closure (S : Set M) := hS ▸ Subsemigroup.mem_top m
      induction hm using Subsemigroup.closure_induction with
      | mem s hs =>
        exact Submonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
      | mul _ _ _ _ iha ihb => exact Submonoid.mul_mem _ iha ihb
  let _ : HasUniqueRoots (WithOne M) := ⟨fun {n} hn x y hxy ↦ by
    let np : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
    let cH : M →ₙ* WithOne M := ⟨WithOne.coe, fun _ _ ↦ rfl⟩
    have hcp (a : M) : (WithOne.coe a : WithOne M) ^ n = WithOne.coe (Semigroup.ppow a np) :=
      (Semigroup.ppow_eq_pow (WithOne.coe a) np).symm.trans (Semigroup.map_ppow cH a np).symm
    cases x <;> cases y <;> dsimp only at hxy
    · rfl
    · rw [one_pow, hcp] at hxy; exact (WithOne.one_ne_coe hxy).elim
    · rw [hcp, one_pow] at hxy; exact (WithOne.coe_ne_one hxy).elim
    · rw [hcp, hcp] at hxy; exact congrArg WithOne.coe (hpc _ _ np (WithOne.coe_inj.mp hxy))⟩
  let A := Additive (WithOne M)
  let _ : IsAffineAddMonoid A := isAffineAddMonoid_additive_iff.mpr
    ((isAffineMonoid_iff (WithOne M)).mpr ⟨inferInstance, inferInstance, inferInstance⟩)
  let _ : AddCancelCommMonoid A :=
    { (inferInstance : AddCommMonoid A) with add_left_cancel := fun _ _ _ ↦ add_left_cancel }
  have hpointed (x y : A) (hxy : x + y = 0) : x = 0 := by
    have hm : Additive.toMul x * Additive.toMul y = 1 := Additive.ofMul.injective hxy
    cases hx : Additive.toMul x with
    | one => exact Additive.toMul.injective hx
    | coe _ =>
      cases hy : Additive.toMul y <;> rw [hx, hy] at hm
      · rw [mul_one] at hm; exact (WithOne.coe_ne_one hm).elim
      · rw [← WithOne.coe_mul] at hm; exact (WithOne.coe_ne_one hm).elim
  let r := AffineAddMonoid.dim A; let ιZ : A →+ (Fin r → ℤ) := AffineAddMonoid.piIntEmbedding A
  let ιQ : A →+ (Fin r → ℚ) :=
    { toFun := fun a j ↦ (ιZ a j : ℚ), map_zero' := by ext; simp, map_add' := by intros; ext; simp }
  have hιQ : Injective ιQ := fun a b hab ↦
    AffineAddMonoid.piIntEmbedding_injective (funext fun j ↦ Int.cast_injective (congrFun hab j))
  obtain ⟨SA, hSA⟩ := AddMonoid.exists_of_isAddFG A
  let C : PointedCone ℚ (Fin r → ℚ) := PointedCone.hull ℚ (↑(SA.image ιQ) : Set (Fin r → ℚ))
  have hmemC (a : A) : ιQ a ∈ C := by
    have ha : a ∈ AddSubmonoid.closure (SA : Set A) := hSA ▸ AddSubmonoid.mem_top a
    induction ha using AddSubmonoid.closure_induction with
    | mem s hs => exact PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem ιQ hs))
    | zero => simpa only [map_zero] using C.zero_mem
    | add _ _ _ _ ihx ihy => rw [map_add]; exact C.add_mem ihx ihy
  have hscale (v : Fin r → ℚ) (hv : v ∈ C) : ∃ (D : ℕ) (a : A), 0 < D ∧ (D : ℚ) • v = ιQ a := by
    obtain ⟨c, hcsupp, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hv
    obtain ⟨D, hDpos, hDz⟩ := exists_pos_nat_mul_rat_int c.support c
    choose! s _ hsu using fun u (hu : u ∈ c.support) ↦ Finset.mem_image.mp (hcsupp hu)
    choose! z hz using hDz; refine ⟨D, ∑ u ∈ c.support, (z u).toNat • s u, hDpos, ?_⟩
    rw [map_sum, ← hcsum, Finsupp.sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hz0 : 0 ≤ z u := by exact_mod_cast hz u hu ▸ mul_nonneg (Nat.cast_nonneg D) (hc0 u)
    have hzn : (((z u).toNat : ℕ) : ℚ) = z u := by exact_mod_cast Int.toNat_of_nonneg hz0
    rw [map_nsmul, hsu u hu, smul_smul, hz u hu, ← hzn, Nat.cast_smul_eq_nsmul]
  have hsalient (v : Fin r → ℚ) (hv : v ∈ C) (hnv : -v ∈ C) : v = 0 := by
    obtain ⟨D₁, a₁, hD₁, ha₁⟩ := hscale v hv; obtain ⟨D₂, a₂, hD₂, ha₂⟩ := hscale (-v) hnv
    have hsumQ : ιQ (D₂ • a₁ + D₁ • a₂) = 0 := by
      rw [map_add, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
        ← ha₁, ← ha₂, smul_neg, smul_neg, smul_smul, smul_smul, mul_comm (D₁ : ℚ) (D₂ : ℚ),
        add_neg_cancel]
    have ha₁0 : a₁ = 0 := nsmul_right_injective hD₂.ne'
      ((hpointed _ _ (hιQ (hsumQ.trans (map_zero ιQ).symm))).trans (nsmul_zero D₂).symm)
    exact (smul_eq_zero.mp (ha₁.trans (by rw [ha₁0, map_zero]))).resolve_left
      (Nat.cast_ne_zero.mpr hD₁.ne')
  obtain ⟨F₀, hF₀⟩ := Submodule.FG.cone_dualFG (C := C) ⟨SA.image ιQ, rfl⟩
  let F : Finset (Module.Dual ℚ (Fin r → ℚ)) := insert 0 F₀
  have hF_mem (v : Fin r → ℚ) : v ∈ C ↔ ∀ φ ∈ F, 0 ≤ φ v := by
    rw [← hF₀, PointedCone.mem_dual]
    exact ⟨fun h φ hφ ↦ (Finset.mem_insert.mp hφ).elim (fun h0 ↦ by simp [h0]) (fun hm ↦ h hm),
      fun h φ hm ↦ h φ (Finset.mem_insert_of_mem hm)⟩
  have hint_form (φ : F) : ∃ ψ : A →+ ℕ, ∀ a b : A, ψ a = ψ b ↔ φ.1 (ιQ a) = φ.1 (ιQ b) := by
    obtain ⟨D, hDpos, hDq⟩ := exists_pos_nat_mul_rat_int Finset.univ (fun j ↦ φ.1 (Pi.single j 1))
    have hDQ : (0 : ℚ) < D := Nat.cast_pos.mpr hDpos
    choose w hw using fun j : Fin r ↦ hDq j (Finset.mem_univ j)
    let δ : A →+ ℤ := { toFun := fun a ↦ ∑ j : Fin r, ιZ a j * w j, map_zero' := by simp
                        map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib] }
    have hδ_eq (a : A) : (δ a : ℚ) = (D : ℚ) * φ.1 (ιQ a) := by
      have hv : (∑ j : Fin r, ιQ a j • Pi.single j (1 : ℚ)) = ιQ a := by ext; simp [Pi.single_apply]
      calc (δ a : ℚ) = ∑ j : Fin r, ιQ a j * (w j : ℚ) := by simp [δ, ιQ]
        _ = ∑ j : Fin r, (D : ℚ) * (ιQ a j * φ.1 (Pi.single j 1)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← hw j]; ring
        _ = (D : ℚ) * φ.1 (ιQ a) := by
          conv_rhs => rw [← hv, map_sum, Finset.mul_sum]; simp only [map_smul, smul_eq_mul]
    have hδ_nn (a : A) : 0 ≤ δ a := by
      exact_mod_cast (hδ_eq a).symm ▸ mul_nonneg hDQ.le ((hF_mem (ιQ a)).mp (hmemC a) φ.1 φ.2)
    refine ⟨{ toFun := fun a ↦ (δ a).toNat, map_zero' := by simp
              map_add' := fun a b ↦ by have := hδ_nn a; have := hδ_nn b; rw [map_add]; omega },
      fun a b ↦ ?_⟩
    have := hδ_nn a; have := hδ_nn b
    exact (show (δ a).toNat = (δ b).toNat ↔ δ a = δ b by omega).trans
      ((Int.cast_inj (α := ℚ)).symm.trans (by rw [hδ_eq a, hδ_eq b, mul_right_inj' hDQ.ne']))
  choose ψ hψ using hint_form; let eF : Fin F.card ≃ F := F.equivFin.symm
  let f : M →ₙ* (Fin F.card → Multiplicative ℕ) :=
    { toFun := fun m i ↦ Multiplicative.ofAdd (ψ (eF i) (Additive.ofMul (WithOne.coe m)))
      map_mul' := fun _ _ ↦ by ext; simp [WithOne.coe_mul, ofAdd_add] }
  refine ⟨F.card, Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 F₀⟩, f, fun m₁ m₂ hm ↦ ?_⟩
  let a₁ : A := Additive.ofMul (WithOne.coe m₁); let a₂ : A := Additive.ofMul (WithOne.coe m₂)
  have hφ_eq (φ : Module.Dual ℚ (Fin r → ℚ)) (hφ : φ ∈ F) : φ (ιQ a₁ - ιQ a₂) = 0 := by
    have hval := Multiplicative.ofAdd.injective (congrFun hm (eF.symm ⟨φ, hφ⟩))
    have hQ_eq := (hψ (eF (eF.symm ⟨φ, hφ⟩)) a₁ a₂).mp hval
    rw [map_sub, show φ = (eF (eF.symm ⟨φ, hφ⟩)).1 by simp, hQ_eq, sub_self]
  exact WithOne.coe_injective (Additive.ofMul.injective (hιQ (sub_eq_zero.mp (hsalient _
    ((hF_mem _).mpr fun φ hφ ↦ by rw [hφ_eq φ hφ])
    ((hF_mem _).mpr fun φ hφ ↦ by rw [map_neg, hφ_eq φ hφ, neg_zero])))))

/-! ### 2. Interaction Semigroup `M(S, φ)` and Length Homomorphism -/

/-- Defining relations `{ (a_i * a_j, a_k * a_l) | ((i, j), (k, l)) ∈ φ }` (`main.tex:419-423`). -/
def interactionRels {n : ℕ} (I : Interaction (Fin n)) :
    Set (FreeSemigroup (Fin n) × FreeSemigroup (Fin n)) :=
  {p | ∃ i j k l : Fin n, I.phi.Adj (i, j) (k, l) ∧
    p = (FreeSemigroup.of i * FreeSemigroup.of j, FreeSemigroup.of k * FreeSemigroup.of l)}
/-- Membership characterization for `interactionRels`. -/
@[simp, grind =] lemma mem_interactionRels_iff {n : ℕ} {I : Interaction (Fin n)}
    {p : FreeSemigroup (Fin n) × FreeSemigroup (Fin n)} : p ∈ interactionRels I ↔
      ∃ i j k l : Fin n, I.phi.Adj (i, j) (k, l) ∧
        p = (FreeSemigroup.of i * FreeSemigroup.of j, FreeSemigroup.of k * FreeSemigroup.of l) :=
  Iff.rfl
/-- The defining relation set `interactionRels I` is finite. -/
theorem finite_interactionRels {n : ℕ} (I : Interaction (Fin n)) : (interactionRels I).Finite :=
  (Set.finite_range fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
    (FreeSemigroup.of q.1.1 * FreeSemigroup.of q.1.2,
     FreeSemigroup.of q.2.1 * FreeSemigroup.of q.2.2)).subset
    fun _ ⟨i, j, k, l, _, h⟩ ↦ ⟨((i, j), (k, l)), h.symm⟩
/-- Interaction semigroup `M(S, φ)` (`main.tex:419-423`). -/
abbrev interactionSemigroup {n : ℕ} (I : Interaction (Fin n)) : Type :=
  PresentedSemigroup (interactionRels I)
/-- Every `interactionSemigroup I` is finitely presented (`Semigroup.IsFinitelyPresented`). -/
theorem isFinitelyPresented_interactionSemigroup {n : ℕ} (I : Interaction (Fin n)) :
    Semigroup.IsFinitelyPresented (interactionSemigroup I) :=
  Semigroup.isFinitelyPresented_presentedSemigroup (finite_interactionRels I)
/-- Every `interactionSemigroup I` is finitely generated (`IsMulFG`). -/
instance instIsMulFGInteractionSemigroup {n : ℕ} (I : Interaction (Fin n)) :
    IsMulFG (interactionSemigroup I) := (isFinitelyPresented_interactionSemigroup I).isMulFG
/-- Word-length homomorphism `len : M(S, φ) →ₙ* Multiplicative ℕ` (`main.tex:424-429`). -/
def interactionLen {n : ℕ} (I : Interaction (Fin n)) :
    interactionSemigroup I →ₙ* Multiplicative ℕ :=
  PresentedSemigroup.lift (fun _ : Fin n ↦ Multiplicative.ofAdd 1) (by
    rintro _ _ ⟨_, _, _, _, _, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp)
/-- Generator evaluation of `interactionLen`. -/
@[simp, grind =] lemma interactionLen_of {n : ℕ} (I : Interaction (Fin n)) (i : Fin n) :
    interactionLen I (PresentedSemigroup.of (interactionRels I) i) = Multiplicative.ofAdd 1 := rfl
/-- Additive length of a word image under `interactionLen`. -/
@[simp, grind =] lemma toAdd_interactionLen_mk {n : ℕ} (I : Interaction (Fin n))
    (w : FreeSemigroup (Fin n)) :
    Multiplicative.toAdd (interactionLen I (PresentedSemigroup.mk (interactionRels I) w)) =
      w.length := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy =>
    rw [map_mul, map_mul, toAdd_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of, ihy]; rfl
/-- Every element of `interactionSemigroup I` has positive length `≥ 1` (`main.tex:424-428`). -/
theorem one_le_interactionLen {n : ℕ} (I : Interaction (Fin n)) (a : interactionSemigroup I) :
    1 ≤ Multiplicative.toAdd (interactionLen I a) := by
  induction a using PresentedSemigroup.inductionOn with | h w =>
  rw [toAdd_interactionLen_mk, ← FreeSemigroup.length_toList, FreeSemigroup.toList_def,
    List.length_cons]; omega
/-- The semigroup `interactionSemigroup I` has no identity element (`main.tex:429`). -/
theorem interactionSemigroup_no_identity {n : ℕ} (I : Interaction (Fin n)) :
    ¬ ∃ e : interactionSemigroup I, ∀ a : interactionSemigroup I, e * a = a ∧ a * e = a := by
  rintro ⟨e, he⟩; have h1 := one_le_interactionLen I e
  have hm := congrArg (fun x ↦ Multiplicative.toAdd (interactionLen I x)) (he e).1
  rw [map_mul, toAdd_mul] at hm; omega

private lemma symmMem_interactionRels_iff {n : ℕ} {I : Interaction (Fin n)}
    {r s : FreeSemigroup (Fin n)} :
    SemigroupPresentation.SymmMem (interactionRels I) r s ↔ (r, s) ∈ interactionRels I :=
  ⟨fun h ↦ h.elim id fun ⟨i, j, k, l, hadj, hEq⟩ ↦ by
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨k, l, i, j, I.symm hadj, rfl⟩, Or.inl⟩

/-- `lem:commuatative-and-exchangeable` (`main.tex:431-464`): `interactionSemigroup I` is
commutative if and only if `I` is exchangeable. -/
theorem commutative_interactionSemigroup_iff {n : ℕ} (I : Interaction (Fin n)) :
    (∀ a b : interactionSemigroup I, a * b = b * a) ↔ I.IsExchangeable := by
  rw [Interaction.isExchangeable_iff]; refine ⟨fun hcomm i j ↦ ?_, fun hexch ↦ ?_⟩
  · have hr := SemigroupPresentation.con_iff_reflTransGen_isElementaryStep.mp
      (PresentedSemigroup.mk_eq_mk_iff.mp
        (hcomm (PresentedSemigroup.of _ i) (PresentedSemigroup.of _ j)))
    have hwalk (w : FreeSemigroup (Fin n))
        (hw : ReflTransGen (SemigroupPresentation.IsElementaryStep (interactionRels I))
          (FreeSemigroup.of i * FreeSemigroup.of j) w) :
        ∃ a b : Fin n, w = FreeSemigroup.of a * FreeSemigroup.of b ∧
          ReflTransGen I.phi.Adj (i, j) (a, b) := by
      induction hw with
      | refl => exact ⟨i, j, rfl, .refl⟩
      | @tail _ v _ huv ih =>
        obtain ⟨a, b, rfl, hpath⟩ := ih; obtain ⟨p, q, r, s, hrs, hu, hv⟩ := huv
        obtain ⟨_, _, k, l, hadj, hEq⟩ := symmMem_interactionRels_iff.mp hrs
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; have hlen := congrArg List.length hu
        simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.length_append,
          List.length_cons, List.length_nil] at hlen
        have hp : p.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hq : q.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hp, hq, List.nil_append, List.append_nil, FreeSemigroup.toList_mul,
          FreeSemigroup.toList_of, List.cons_append, List.cons.injEq, and_true] at hu hv
        rcases hu with ⟨rfl, rfl⟩
        exact ⟨k, l, FreeSemigroup.toList_injective (by simpa using hv), hpath.tail hadj⟩
    obtain ⟨a, b, hw, hpath⟩ := hwalk _ hr; have hlist := congrArg FreeSemigroup.toList hw
    simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
      List.nil_append, List.cons.injEq, and_true] at hlist
    rcases hlist with ⟨rfl, rfl⟩; exact hpath
  · have hstep (p q : Fin n × Fin n) (hpq : ReflTransGen I.phi.Adj p q) :
        PresentedSemigroup.of (interactionRels I) p.1 *
          PresentedSemigroup.of (interactionRels I) p.2 =
        PresentedSemigroup.of (interactionRels I) q.1 *
          PresentedSemigroup.of (interactionRels I) q.2 := by
      induction hpq with
      | refl => rfl
      | @tail u v _ huv ih =>
        refine ih.trans ?_; simpa only [map_mul, PresentedSemigroup.mk_of] using
          PresentedSemigroup.mk_eq_mk_of_mem (R := interactionRels I) ⟨u.1, u.2, v.1, v.2, huv, rfl⟩
    have hgw (i : Fin n) (q : interactionSemigroup I) :
        PresentedSemigroup.of (interactionRels I) i * q =
          q * PresentedSemigroup.of (interactionRels I) i := by
      induction q using PresentedSemigroup.inductionOn with | h w =>
      induction w using FreeSemigroup.recOnMul with
      | ih1 j => exact hstep (i, j) (j, i) (hexch i j)
      | ih2 j _ _ ihy =>
        rw [map_mul, PresentedSemigroup.mk_of, ← mul_assoc, hstep (i, j) (j, i) (hexch i j),
          mul_assoc, ihy, ← mul_assoc]
    intro q₁ q₂; induction q₁ using PresentedSemigroup.inductionOn with | h u =>
    induction u using FreeSemigroup.recOnMul with
    | ih1 i => exact hgw i q₂
    | ih2 i _ _ ihx =>
      rw [map_mul, PresentedSemigroup.mk_of, mul_assoc, ihx, ← mul_assoc, hgw i q₂, mul_assoc]
/-- Commutative semigroup structure on `interactionSemigroup I` induced by `I.IsExchangeable`. -/
@[instance_reducible] def commSemigroupOfExchangeable {n : ℕ} {I : Interaction (Fin n)}
    (hI : I.IsExchangeable) : CommSemigroup (interactionSemigroup I) :=
  { PresentedSemigroup.instSemigroup (interactionRels I) with
    mul_comm := (commutative_interactionSemigroup_iff I).mpr hI }

/-! ### 3. Conserved Quantities vs. Additive Real Homomorphisms (`lem:isom-of-vector-space`) -/

/-- Additive group structure on `interactionSemigroup I →ₙ* Multiplicative ℝ` (`main.tex:466`). -/
noncomputable instance instAddCommGroupHomMultiplicativeReal {n : ℕ} (I : Interaction (Fin n)) :
    AddCommGroup (interactionSemigroup I →ₙ* Multiplicative ℝ) :=
  let toR (f : interactionSemigroup I →ₙ* Multiplicative ℝ) (a) := Multiplicative.toAdd (f a)
  let hinj : Injective toR :=
    fun _ _ h ↦ MulHom.ext fun a ↦ Multiplicative.toAdd.injective (congrFun h a)
  let _ : Zero (interactionSemigroup I →ₙ* Multiplicative ℝ) := ⟨⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩⟩
  let _ : Add (interactionSemigroup I →ₙ* Multiplicative ℝ) :=
    ⟨fun f g ↦ ⟨fun a ↦ f a * g a, fun _ _ ↦ by rw [map_mul f, map_mul g]; ac_rfl⟩⟩
  let _ : Neg (interactionSemigroup I →ₙ* Multiplicative ℝ) :=
    ⟨fun f ↦ ⟨fun a ↦ (f a)⁻¹, fun _ _ ↦ by rw [map_mul f, mul_inv, mul_comm]⟩⟩
  let _ : Sub (interactionSemigroup I →ₙ* Multiplicative ℝ) :=
    ⟨fun f g ↦ ⟨fun a ↦ f a * (g a)⁻¹, fun _ _ ↦ by rw [map_mul f, map_mul g, mul_inv]; ac_rfl⟩⟩
  let _ : SMul ℕ (interactionSemigroup I →ₙ* Multiplicative ℝ) :=
    ⟨fun k f ↦ ⟨fun a ↦ (f a) ^ k, fun _ _ ↦ by rw [map_mul f, mul_pow]⟩⟩
  let _ : SMul ℤ (interactionSemigroup I →ₙ* Multiplicative ℝ) :=
    ⟨fun k f ↦ ⟨fun a ↦ (f a) ^ k, fun _ _ ↦ by rw [map_mul f, mul_zpow]⟩⟩
  hinj.addCommGroup toR rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f k ↦ funext fun a ↦ toAdd_pow (f a) k) (fun f k ↦ funext fun a ↦ toAdd_zpow (f a) k)
/-- `ℝ`-vector space structure on `interactionSemigroup I →ₙ* Multiplicative ℝ` (`main.tex:466`). -/
noncomputable instance instModuleHomMultiplicativeReal {n : ℕ} (I : Interaction (Fin n)) :
    Module ℝ (interactionSemigroup I →ₙ* Multiplicative ℝ) :=
  let toR (f : interactionSemigroup I →ₙ* Multiplicative ℝ) (a) := Multiplicative.toAdd (f a)
  let hinj : Injective toR :=
    fun _ _ h ↦ MulHom.ext fun a ↦ Multiplicative.toAdd.injective (congrFun h a)
  let _ : SMul ℝ (interactionSemigroup I →ₙ* Multiplicative ℝ) :=
    ⟨fun c f ↦ { toFun := fun a ↦ Multiplicative.ofAdd (c * Multiplicative.toAdd (f a))
                 map_mul' := fun _ _ ↦ by rw [map_mul f, toAdd_mul, mul_add, ofAdd_add] }⟩
  hinj.module ℝ ⟨⟨toR, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
@[simp] private lemma hom_add_apply {n : ℕ} {I : Interaction (Fin n)}
    (f g : interactionSemigroup I →ₙ* Multiplicative ℝ) (a : interactionSemigroup I) :
    (f + g) a = f a * g a := rfl
@[simp] private lemma hom_smul_apply {n : ℕ} {I : Interaction (Fin n)} (c : ℝ)
    (f : interactionSemigroup I →ₙ* Multiplicative ℝ) (a : interactionSemigroup I) :
    (c • f) a = Multiplicative.ofAdd (c * Multiplicative.toAdd (f a)) := rfl

/-- `lem:isom-of-vector-space` (`main.tex:468-502`): `ℝ`-linear isomorphism
`I.mapPhi ≃ₗ[ℝ] (interactionSemigroup I →ₙ* Multiplicative ℝ)` given by `ξ_M(a_i) = ξ(i)`. -/
noncomputable def mapPhiEquivSemigroupHom {n : ℕ} (I : Interaction (Fin n)) :
    I.mapPhi ≃ₗ[ℝ] (interactionSemigroup I →ₙ* Multiplicative ℝ) where
  toFun ξ := PresentedSemigroup.lift (fun i ↦ Multiplicative.ofAdd ((ξ : Fin n → ℝ) i)) (by
    rintro _ _ ⟨i, j, k, l, hadj, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    simp only [map_mul, FreeSemigroup.lift_of, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (ξ.2 i j k l hadj))
  map_add' _ _ := PresentedSemigroup.ext fun _ ↦ by
    simp only [PresentedSemigroup.lift_of, hom_add_apply, Submodule.coe_add, Pi.add_apply,
      ofAdd_add]
  map_smul' _ _ := PresentedSemigroup.ext fun _ ↦ by
    simp only [PresentedSemigroup.lift_of, hom_smul_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, toAdd_ofAdd, RingHom.id_apply]
  invFun ψ := ⟨fun i ↦ Multiplicative.toAdd (ψ (PresentedSemigroup.of (interactionRels I) i)),
    fun i j k l hadj ↦ by
      have hrel := PresentedSemigroup.mk_eq_mk_of_mem (R := interactionRels I)
        ⟨i, j, k, l, hadj, rfl⟩
      simpa only [map_mul, PresentedSemigroup.mk_of, toAdd_mul] using
        congrArg (fun x ↦ Multiplicative.toAdd (ψ x)) hrel⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := PresentedSemigroup.ext fun _ ↦ ofAdd_toAdd _
/-- Generator evaluation of `mapPhiEquivSemigroupHom`. -/
@[simp] lemma mapPhiEquivSemigroupHom_apply_of {n : ℕ} (I : Interaction (Fin n)) (ξ : I.mapPhi)
    (i : Fin n) : mapPhiEquivSemigroupHom I ξ (PresentedSemigroup.of (interactionRels I) i) =
      Multiplicative.ofAdd ((ξ : Fin n → ℝ) i) := by simp [mapPhiEquivSemigroupHom]
/-- Additive generator evaluation of `mapPhiEquivSemigroupHom`. -/
lemma toAdd_mapPhiEquivSemigroupHom_apply_of {n : ℕ} (I : Interaction (Fin n))
    (ξ : I.mapPhi) (i : Fin n) : Multiplicative.toAdd
      (mapPhiEquivSemigroupHom I ξ (PresentedSemigroup.of (interactionRels I) i)) =
      (ξ : Fin n → ℝ) i := by simp [mapPhiEquivSemigroupHom]
/-- Inverse evaluation of `mapPhiEquivSemigroupHom` on states. -/
@[simp] lemma mapPhiEquivSemigroupHom_symm_apply {n : ℕ} (I : Interaction (Fin n))
    (ψ : interactionSemigroup I →ₙ* Multiplicative ℝ) (i : Fin n) :
    ((mapPhiEquivSemigroupHom I).symm ψ : Fin n → ℝ) i =
      Multiplicative.toAdd (ψ (PresentedSemigroup.of (interactionRels I) i)) := by
  simp [mapPhiEquivSemigroupHom]

/-! ### 4. Configuration Elements, Surjectivity, and Component Equivalence -/

/-- Sorted list `0^{#{η = 0}} ++ ⋯ ++ (n - 1)^{#{η = n - 1}}` of states of `η : X → Fin n`. -/
def configList {n : ℕ} {X : Type*} [Fintype X] (η : X → Fin n) : List (Fin n) :=
  (List.finRange n).flatMap fun i ↦ List.replicate (Finset.univ.filter fun x ↦ η x = i).card i
private lemma count_configList {n : ℕ} {X : Type*} [Fintype X] (η : X → Fin n) (c : Fin n) :
    (configList η).count c = (Finset.univ.filter fun x ↦ η x = c).card := by
  simp only [configList, List.count_flatMap, Function.comp_def, List.count_replicate]
  rw [show ((List.finRange n).map fun i : Fin n ↦
      if i == c then (Finset.univ.filter fun x ↦ η x = i).card else 0).sum =
      ∑ i : Fin n, if i = c then (Finset.univ.filter fun x ↦ η x = i).card else 0 by
    rw [← Fin.sum_univ_def]; congr 1; ext i; simp [beq_iff_eq],
    Finset.sum_ite_eq' Finset.univ c]; simp
private lemma length_configList {n : ℕ} {X : Type*} [Fintype X] (η : X → Fin n) :
    (configList η).length = Fintype.card X := by
  simp only [configList, List.length_flatMap, List.length_replicate]
  rw [show ((List.finRange n).map _).sum = ∑ i : Fin n, _ from (Fin.sum_univ_def _).symm,
    ← Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (η x)), Finset.card_univ]
/-- `configList η` is nonempty whenever `X` is nonempty. -/
theorem configList_ne_nil {n : ℕ} {X : Type*} [Fintype X] [Nonempty X] (η : X → Fin n) :
    configList η ≠ [] := fun h ↦
  (Fintype.card_pos (α := X)).ne (by have hlen := length_configList η; rwa [h] at hlen)
/-- Canonical sorted word in `FreeSemigroup (Fin n)` representing `η : X → Fin n`. -/
def configWord {n : ℕ} {X : Type*} [Fintype X] [Nonempty X] (η : X → Fin n) :
    FreeSemigroup (Fin n) := ⟨(configList η).head (configList_ne_nil η), (configList η).tail⟩
@[simp] private lemma toList_configWord {n : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (η : X → Fin n) : (configWord η).toList = configList η :=
  List.cons_head_tail (configList_ne_nil η)
/-- Image `η_M` of a configuration `η : X → Fin n` in `interactionSemigroup I` (`main.tex:506`). -/
def configElem {n : ℕ} (I : Interaction (Fin n)) {X : Type*} [Fintype X] [Nonempty X]
    (η : X → Fin n) : interactionSemigroup I :=
  PresentedSemigroup.mk (interactionRels I) (configWord η)
/-- Additive word length of `configElem I η` equals `Fintype.card X`. -/
@[grind =] lemma toAdd_interactionLen_configElem {n : ℕ} (I : Interaction (Fin n))
    {X : Type*} [Fintype X] [Nonempty X] (η : X → Fin n) :
    Multiplicative.toAdd (interactionLen I (configElem I η)) = Fintype.card X := by
  rw [configElem, toAdd_interactionLen_mk, ← FreeSemigroup.length_toList, toList_configWord,
    length_configList]
/-- Multiplicative word length of `configElem I η`. -/
@[simp, grind =] lemma interactionLen_configElem {n : ℕ} (I : Interaction (Fin n)) {X : Type*}
    [Fintype X] [Nonempty X] (η : X → Fin n) :
    interactionLen I (configElem I η) = Multiplicative.ofAdd (Fintype.card X) :=
  Multiplicative.toAdd.injective (toAdd_interactionLen_configElem I η)
/-- `ξ_M(η_M) = ξ_X(η)` (`main.tex:606, 628`). -/
@[simp, grind =] theorem toAdd_mapPhiEquivSemigroupHom_configElem {n : ℕ} (I : Interaction (Fin n))
    {X : Type*} [Fintype X] [Nonempty X] (ξ : I.mapPhi) (η : X → Fin n) :
    Multiplicative.toAdd (mapPhiEquivSemigroupHom I ξ (configElem I η)) =
      Interaction.configSum (ξ : Fin n → ℝ) η := by
  have hword (w : FreeSemigroup (Fin n)) : Multiplicative.toAdd
      (FreeSemigroup.lift (fun i ↦ Multiplicative.ofAdd ((ξ : Fin n → ℝ) i)) w) =
      (w.toList.map (ξ : Fin n → ℝ)).sum := by
    induction w using FreeSemigroup.recOnMul with
    | ih1 _ => simp
    | ih2 _ _ _ ihy => simp [FreeSemigroup.toList_mul, ← ihy]
  have hflat (l : List (Fin n)) (g : Fin n → List ℝ) :
      (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  have hlift : mapPhiEquivSemigroupHom I ξ (configElem I η) =
      FreeSemigroup.lift (fun i ↦ Multiplicative.ofAdd ((ξ : Fin n → ℝ) i)) (configWord η) := by
    simp [mapPhiEquivSemigroupHom, configElem]; rfl
  rw [hlift, hword, toList_configWord]
  simp only [configList, List.map_flatMap, hflat, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul]
  rw [show ((List.finRange n).map _).sum = ∑ i : Fin n, _ from (Fin.sum_univ_def _).symm,
    Interaction.configSum_def, ← Finset.sum_fiberwise_of_maps_to
      (fun x _ ↦ Finset.mem_univ (η x)) fun x ↦ (ξ : Fin n → ℝ) (η x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ show (ξ : Fin n → ℝ) (η x) = (ξ : Fin n → ℝ) i by
    rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]

private lemma mk_eq_of_count_eq {n : ℕ} {I : Interaction (Fin n)} (hI : I.IsExchangeable)
    {u v : FreeSemigroup (Fin n)} (hcnt : ∀ c : Fin n, u.toList.count c = v.toList.count c) :
    PresentedSemigroup.mk (interactionRels I) u = PresentedSemigroup.mk (interactionRels I) v := by
  let _ : CommSemigroup (interactionSemigroup I) := commSemigroupOfExchangeable hI
  have hprod (w : FreeSemigroup (Fin n)) :
      (FreeSemigroup.lift (PresentedSemigroup.of (interactionRels I)) w :
        WithOne (interactionSemigroup I)) =
      (w.toList.map fun a ↦ (PresentedSemigroup.of (interactionRels I) a : WithOne _)).prod := by
    induction w using FreeSemigroup.recOnMul with
    | ih1 _ => simp
    | ih2 _ _ _ ihy => simp [FreeSemigroup.toList_mul, WithOne.coe_mul, ← ihy]
  have hmk : FreeSemigroup.lift (PresentedSemigroup.of (interactionRels I)) =
      PresentedSemigroup.mk (interactionRels I) := FreeSemigroup.hom_ext rfl
  rw [← hmk]; refine WithOne.coe_injective ?_
  rw [hprod, hprod]; exact ((List.perm_iff_count.mpr hcnt).map _).prod_eq
private lemma card_filter_comp_equiv {X Y α : Type*} [Fintype X] [Fintype Y] [DecidableEq α]
    (e : X ≃ Y) (g : Y → α) (c : α) :
    (Finset.univ.filter fun x ↦ g (e x) = c).card = (Finset.univ.filter fun y ↦ g y = c).card :=
  Finset.card_bij (fun x _ ↦ e x)
    (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩, e.apply_symm_apply y⟩)

/-- `lem:inter-to-semig-surj` (`main.tex:506-522`): for exchangeable `I` and nonempty finite `X`,
every `a : interactionSemigroup I` with length `Fintype.card X` is `configElem I η` for some `η`. -/
theorem configElem_surjective {n : ℕ} {I : Interaction (Fin n)} (hI : I.IsExchangeable)
    {X : Type*} [Fintype X] [Nonempty X] (a : interactionSemigroup I)
    (ha : Multiplicative.toAdd (interactionLen I a) = Fintype.card X) :
    ∃ η : X → Fin n, configElem I η = a := by
  induction a using PresentedSemigroup.inductionOn with | h w =>
  rw [toAdd_interactionLen_mk, ← FreeSemigroup.length_toList] at ha
  let e : X ≃ Fin w.toList.length := (Fintype.equivFin X).trans (finCongr ha.symm)
  refine ⟨fun x ↦ w.toList.get (e x), mk_eq_of_count_eq hI fun c ↦ ?_⟩
  rw [toList_configWord, count_configList, card_filter_comp_equiv e w.toList.get c]
  conv_rhs => rw [← List.ofFn_get w.toList]
  rw [List.count_eq_countP, List.countP_ofFn]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ (beq_iff_eq ..).symm)

private lemma card_filter_eq_erase_two {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (η : X → Fin n) {x y : X} (hxy : x ≠ y) (c : Fin n) :
    (Finset.univ.filter fun z ↦ η z = c).card = (if η x = c then 1 else 0) +
      (if η y = c then 1 else 0) +
        (((Finset.univ.erase x).erase y).filter fun z ↦ η z = c).card := by
  simp only [Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩), add_assoc]
private lemma toWCC_eq_of_same_counts {n : ℕ} {I : Interaction (Fin n)} (hI : I.IsExchangeable)
    {X : Type*} [Fintype X] {G : SimpleGraph X} (hG : G.Connected) :
    ∀ (d : ℕ) (η₁ η₂ : X → Fin n),
      (Finset.univ.filter fun z ↦ η₁ z ≠ η₂ z).card = d →
      (∀ c : Fin n, (Finset.univ.filter fun z ↦ η₁ z = c).card =
        (Finset.univ.filter fun z ↦ η₂ z = c).card) →
      (I.configDigraph G).toWCC η₁ = (I.configDigraph G).toWCC η₂ := by
  classical
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro η₁ η₂ hd hcnt
  rcases eq_or_ne (Finset.univ.filter fun z ↦ η₁ z ≠ η₂ z) ∅ with hemp | hne
  · rw [show η₁ = η₂ from funext fun z ↦ by
      by_contra hz
      exact Finset.notMem_empty z (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)]
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hne_x : η₁ x ≠ η₂ x := (Finset.mem_filter.mp hx).2; let c := η₂ x
    have hnot_sub : ¬ (Finset.univ.filter fun z ↦ η₁ z = c) ⊆
        (Finset.univ.filter fun z ↦ η₂ z = c) := fun hsub ↦ by
      have hx1 : x ∈ Finset.univ.filter (fun z ↦ η₁ z = c) :=
        (Finset.eq_of_subset_of_card_le hsub (hcnt c).ge).symm ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
      exact hne_x (Finset.mem_filter.mp hx1).2
    obtain ⟨y, hy1, hy2⟩ := Finset.not_subset.mp hnot_sub
    have hη₁y : η₁ y = c := (Finset.mem_filter.mp hy1).2
    have hη₂y : η₂ y ≠ c := fun h ↦ hy2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
    let η₁' := Interaction.configSwap η₁ x y
    have hcnt' (c' : Fin n) : (Finset.univ.filter fun z ↦ η₁' z = c').card =
        (Finset.univ.filter fun z ↦ η₂ z = c').card := by
      rw [Finset.filter_congr (q := fun z ↦ η₁ (Equiv.swap x y z) = c')
        fun z _ ↦ by simp [η₁', Interaction.configSwap_apply]]
      exact (card_filter_comp_equiv (Equiv.swap x y) η₁ c').trans (hcnt c')
    have hsub_diff : (Finset.univ.filter fun z ↦ η₁' z ≠ η₂ z) ⊆
        (Finset.univ.filter fun z ↦ η₁ z ≠ η₂ z).erase x := fun z hz ↦ by
      have hz' : η₁' z ≠ η₂ z := (Finset.mem_filter.mp hz).2
      have hzx : z ≠ x := fun h ↦ hz' (by
        subst h; rw [show η₁' z = _ from Interaction.configSwap_apply _ _ _ _,
          Equiv.swap_apply_left, hη₁y])
      refine Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩⟩
      by_cases hzy : z = y
      · subst hzy; exact fun h ↦ hη₂y (h.symm.trans hη₁y)
      · rwa [show η₁' z = _ from Interaction.configSwap_apply _ _ _ _,
          Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz'
    have hlt : (Finset.univ.filter fun z ↦ η₁' z ≠ η₂ z).card < d :=
      lt_of_le_of_lt (Finset.card_le_card hsub_diff) (hd ▸ Finset.card_erase_lt_of_mem hx)
    exact (I.configSwap_toWCC_eq_of_isExchangeable hI hG η₁ x y).trans
      (ih _ hlt η₁' η₂ rfl hcnt')

/-- `lem:path-and-equation` (`main.tex:527-586`): for exchangeable `I` and finite connected `G`,
two configurations lie in the same component of `I.configDigraph G` iff their images in
`interactionSemigroup I` agree. -/
theorem configDigraph_toWCC_eq_iff_configElem_eq {n : ℕ} {I : Interaction (Fin n)}
    (hI : I.IsExchangeable) {X : Type*} [Fintype X] [Nonempty X] {G : SimpleGraph X}
    (hG : G.Connected) (η η' : X → Fin n) :
    (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC η' ↔
      configElem I η = configElem I η' := by
  classical
  let _ : CommSemigroup (interactionSemigroup I) := commSemigroupOfExchangeable hI
  refine ⟨fun hwcc ↦ ?_, fun heq ↦ ?_⟩
  · rw [I.configDigraph_toWCC_eq_iff G] at hwcc; induction hwcc with
    | refl => rfl
    | @tail ζ₁ ζ₂ _ hadj ih =>
      refine ih.trans ?_; obtain ⟨x, y, hxy_adj, hphi, hrest⟩ := hadj
      have hxy : x ≠ y := G.ne_of_adj hxy_adj; let rem : Finset X := (Finset.univ.erase x).erase y
      let lrem : List (Fin n) := rem.toList.map ζ₁
      let w₁ : FreeSemigroup (Fin n) := ⟨ζ₁ x, ζ₁ y :: lrem⟩
      let w₂ : FreeSemigroup (Fin n) := ⟨ζ₂ x, ζ₂ y :: lrem⟩
      have hstep : SemigroupPresentation.IsElementaryStep (interactionRels I) w₁ w₂ :=
        ⟨1, FreeMonoid.ofList lrem, _, _, Or.inl ⟨ζ₁ x, ζ₁ y, ζ₂ x, ζ₂ y, hphi, rfl⟩,
          by simp [w₁, FreeSemigroup.toList_def], by simp [w₂, FreeSemigroup.toList_def]⟩
      have hmk_eq : PresentedSemigroup.mk (interactionRels I) w₁ =
          PresentedSemigroup.mk (interactionRels I) w₂ :=
        PresentedSemigroup.mk_eq_mk_iff.mpr
          (SemigroupPresentation.con_iff_reflTransGen_isElementaryStep.mpr (.single hstep))
      have hlrem (c : Fin n) : lrem.count c = (rem.filter fun z ↦ ζ₁ z = c).card := by
        rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (rem.nodup_toList.filter _)]
        congr 1; ext z; simp [beq_iff_eq]
      have hrem2 (c : Fin n) :
          (rem.filter fun z ↦ ζ₁ z = c).card = (rem.filter fun z ↦ ζ₂ z = c).card :=
        congrArg Finset.card (Finset.filter_congr fun z hz ↦ by
          rw [hrest z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            (Finset.mem_erase.mp hz).1])
      refine (mk_eq_of_count_eq hI fun c ↦ ?_).trans
        (hmk_eq.trans (mk_eq_of_count_eq hI fun c ↦ ?_))
      · rw [toList_configWord, count_configList, card_filter_eq_erase_two ζ₁ hxy c]
        simp only [w₁, FreeSemigroup.toList_def, List.count_cons, beq_iff_eq, hlrem c, rem]; omega
      · rw [toList_configWord, count_configList, card_filter_eq_erase_two ζ₂ hxy c, ← hrem2 c]
        simp only [w₂, FreeSemigroup.toList_def, List.count_cons, beq_iff_eq, hlrem c, rem]; omega
  · have hcon := SemigroupPresentation.con_iff_reflTransGen_isElementaryStep.mp
      (PresentedSemigroup.mk_eq_mk_iff.mp heq)
    have hind (w : FreeSemigroup (Fin n))
        (hw : ReflTransGen (SemigroupPresentation.IsElementaryStep (interactionRels I))
          (configWord η) w) :
        ∃ ζ : X → Fin n, (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC ζ ∧
          ∀ c : Fin n, (Finset.univ.filter fun z ↦ ζ z = c).card = w.toList.count c := by
      induction hw with
      | refl => exact ⟨η, rfl, fun c ↦ by rw [toList_configWord, count_configList]⟩
      | @tail w₁ w₂ _ hstep ih =>
        obtain ⟨η₁, hw₁_wcc, hrep⟩ := ih; obtain ⟨p, q, r, s, hrs, hw₁, hw₂⟩ := hstep
        obtain ⟨j, k, j', k', hadj_phi, hEq⟩ := symmMem_interactionRels_iff.mp hrs
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hcnt_w {r₀ s₀ : Fin n} {v : FreeSemigroup (Fin n)} (hv : v.toList = p.toList ++
            (FreeSemigroup.of r₀ * FreeSemigroup.of s₀).toList ++ q.toList) (c : Fin n) :
            v.toList.count c = p.toList.count c + q.toList.count c +
              (if r₀ = c then 1 else 0) + (if s₀ = c then 1 else 0) := by
          rw [hv]; simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.count_append,
            List.count_cons, List.count_nil, beq_iff_eq]; omega
        obtain ⟨x, y, hxy, hηx, hηy⟩ : ∃ x y : X, x ≠ y ∧ η₁ x = j ∧ η₁ y = k := by
          by_cases hjk : j = k
          · subst hjk; have hcnt2 : 2 ≤ (Finset.univ.filter fun z ↦ η₁ z = j).card := by
              rw [hrep j, hcnt_w hw₁ j]; simp
            obtain ⟨x, hx, y, hy, hxy⟩ :=
              Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hcnt2)
            exact ⟨x, y, hxy, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp
              (by rw [hrep j, hcnt_w hw₁ j]; simp : 0 < (Finset.univ.filter _).card)
            obtain ⟨y, hy⟩ := Finset.card_pos.mp
              (by rw [hrep k, hcnt_w hw₁ k]; simp : 0 < (Finset.univ.filter _).card)
            have hηx := (Finset.mem_filter.mp hx).2; have hηy := (Finset.mem_filter.mp hy).2
            exact ⟨x, y, fun h ↦ hjk (hηx.symm.trans (h ▸ hηy)), hηx, hηy⟩
        let η₂ : X → Fin n := fun z ↦ if z = x then j' else if z = y then k' else η₁ z
        obtain ⟨z, hzy⟩ : ∃ z : X, G.Adj z y := by
          obtain ⟨walk⟩ := hG.preconnected y x; cases walk with
          | nil => exact (hxy.symm rfl).elim | @cons _ z _ hadj _ => exact ⟨z, hadj.symm⟩
        have hzy_ne : z ≠ y := G.ne_of_adj hzy
        have hwcc_step : (I.configDigraph G).Adj (Interaction.configSwap η₁ x z)
            (Interaction.configSwap η₂ x z) := by
          refine ⟨z, y, hzy, ?_, fun u huz huy ↦ ?_⟩
          · rw [Interaction.configSwap_apply, Interaction.configSwap_apply,
              Interaction.configSwap_apply, Interaction.configSwap_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hxy.symm hzy_ne.symm, hηx, hηy]
            simpa only [η₂, ↓reduceIte, hxy.symm] using hadj_phi
          · rw [Interaction.configSwap_apply, Interaction.configSwap_apply]
            by_cases hux : u = x
            · subst hux; simp [Equiv.swap_apply_left, η₂, Ne.symm huz, hzy_ne]
            · simp [Equiv.swap_apply_of_ne_of_ne hux huz, η₂, hux, huy]
        refine ⟨η₂, hw₁_wcc.trans ((I.configSwap_toWCC_eq_of_isExchangeable hI hG η₁ x z).trans
          ((Digraph.toWCC_eq_of_adj hwcc_step).trans
            (I.configSwap_toWCC_eq_of_isExchangeable hI hG η₂ x z).symm)), fun c ↦ ?_⟩
        have h1 := card_filter_eq_erase_two η₁ hxy c; have h2 := card_filter_eq_erase_two η₂ hxy c
        have hrest : (((Finset.univ.erase x).erase y).filter fun u ↦ η₂ u = c) =
            (((Finset.univ.erase x).erase y).filter fun u ↦ η₁ u = c) :=
          Finset.filter_congr fun u hu ↦ by
            simp [η₂, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,
              (Finset.mem_erase.mp hu).1]
        have hr1 := hrep c; have hc1 := hcnt_w hw₁ c; have hc2 := hcnt_w hw₂ c
        have h2x : η₂ x = j' := by simp [η₂]
        have h2y : η₂ y = k' := by simp [η₂, hxy.symm]
        rw [hηx, hηy] at h1; rw [h2x, h2y, hrest] at h2; omega
    obtain ⟨ζ, hwcc, hrep⟩ := hind _ hcon
    refine hwcc.trans (toWCC_eq_of_same_counts hI hG _ ζ η' rfl fun c ↦ ?_)
    rw [hrep c, toList_configWord, count_configList]

/-! ### 5. Characterization of Irreducible Quantification (`thm:ccpcs-is-irred-q`) -/

private lemma eq_of_forall_mapPhi_eq {n : ℕ} {I : Interaction (Fin n)} (hsep : I.IsSeparable)
    (hexch : I.IsExchangeable) (hirr : I.IsIrreduciblyQuantified) {a b : interactionSemigroup I}
    (hξ : ∀ ξ : I.mapPhi, mapPhiEquivSemigroupHom I ξ a = mapPhiEquivSemigroupHom I ξ b) :
    a = b := by
  let ξ₁ : I.mapPhi := ⟨Function.const (Fin n) (1 : ℝ), I.isConserved_const 1⟩
  let natCastHom : Multiplicative ℕ →ₙ* Multiplicative ℝ :=
    ⟨fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x : ℕ) : ℝ),
      fun _ _ ↦ by simp only [toAdd_mul, Nat.cast_add, ofAdd_add]⟩
  have hconst_hom : mapPhiEquivSemigroupHom I ξ₁ = natCastHom.comp (interactionLen I) :=
    PresentedSemigroup.ext fun i ↦ by simp [mapPhiEquivSemigroupHom, ξ₁, natCastHom]
  have hlen : Multiplicative.toAdd (interactionLen I a) =
      Multiplicative.toAdd (interactionLen I b) := by
    have h1 := congrArg Multiplicative.toAdd (hconst_hom ▸ hξ ξ₁)
    simpa only [MulHom.coe_comp, comp_apply, natCastHom, MulHom.coe_mk, toAdd_ofAdd, Nat.cast_inj]
      using h1
  let k : ℕ := Multiplicative.toAdd (interactionLen I a)
  have hk_pos : 0 < k := one_le_interactionLen I a
  by_cases hk1 : k = 1
  · have hex_gen (x : interactionSemigroup I) (hx : Multiplicative.toAdd (interactionLen I x) = 1) :
        ∃ i : Fin n, x = PresentedSemigroup.of (interactionRels I) i := by
      induction x using PresentedSemigroup.inductionOn with | h w =>
      rw [toAdd_interactionLen_mk, ← FreeSemigroup.length_toList, FreeSemigroup.toList_def,
        List.length_cons] at hx
      exact ⟨w.head, congrArg (PresentedSemigroup.mk (interactionRels I))
        (FreeSemigroup.ext rfl (List.eq_nil_of_length_eq_zero (by omega)))⟩
    obtain ⟨i, ha_i⟩ := hex_gen a hk1; obtain ⟨j, hb_j⟩ := hex_gen b (hlen.symm.trans hk1)
    rw [ha_i, hb_j]; exact congrArg _ (hsep i j fun ξ ↦ by
      have h1 := congrArg Multiplicative.toAdd (hξ ξ)
      rwa [ha_i, hb_j, toAdd_mapPhiEquivSemigroupHom_apply_of,
        toAdd_mapPhiEquivSemigroupHom_apply_of] at h1)
  · let _ : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    have hG : (⊤ : SimpleGraph (Fin k)).Connected :=
      ⟨fun u v ↦ by rcases eq_or_ne u v with rfl | h; exacts [⟨.nil⟩, ⟨.cons h .nil⟩]⟩
    obtain ⟨ηa, hηa⟩ := configElem_surjective hexch (X := Fin k) a (by simp [k])
    obtain ⟨ηb, hηb⟩ := configElem_surjective hexch (X := Fin k) b (by simp [← hlen, k])
    rw [← hηa, ← hηb]
    refine (configDigraph_toWCC_eq_iff_configElem_eq hexch hG ηa ηb).mp (hirr ⊤ hG ηa ηb fun ξ ↦ ?_)
    rw [← toAdd_mapPhiEquivSemigroupHom_configElem, ← toAdd_mapPhiEquivSemigroupHom_configElem,
      hηa, hηb, hξ ξ]

/-- `thm:ccpcs-is-irred-q` (`main.tex:591-633`): a separable, exchangeable interaction `(S, φ)` on
`Fin n` is irreducibly quantified if and only if `interactionSemigroup I` is cancellative and
power-cancellative. -/
theorem isIrreduciblyQuantified_iff_cancel_and_powerCancel {n : ℕ} {I : Interaction (Fin n)}
    (hsep : I.IsSeparable) (hexch : I.IsExchangeable) :
    I.IsIrreduciblyQuantified ↔
      IsCancelMul (interactionSemigroup I) ∧ IsPowerCancellative (interactionSemigroup I) := by
  let _ : CommSemigroup (interactionSemigroup I) := commSemigroupOfExchangeable hexch
  refine ⟨fun hirr ↦ ?_, fun h ↦ ?_⟩
  · have hleft (a b c : interactionSemigroup I) (habc : a * b = a * c) : b = c :=
      eq_of_forall_mapPhi_eq hsep hexch hirr fun ξ ↦ by
        have hm := congrArg (mapPhiEquivSemigroupHom I ξ) habc
        rw [map_mul, map_mul] at hm; exact mul_left_cancel hm
    refine ⟨{ mul_left_cancel := hleft
              mul_right_cancel := fun a b c h ↦
                hleft a b c (by dsimp only at h; rwa [mul_comm b a, mul_comm c a] at h) },
      fun a b N habN ↦ eq_of_forall_mapPhi_eq hsep hexch hirr fun ξ ↦ ?_⟩
    have hp := congrArg (fun x ↦ Multiplicative.toAdd (mapPhiEquivSemigroupHom I ξ x)) habN
    rw [Semigroup.map_ppow, Semigroup.map_ppow, Semigroup.ppow_eq_pow, Semigroup.ppow_eq_pow,
      toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at hp
    exact Multiplicative.toAdd.injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr N.ne_zero) hp)
  · rw [Interaction.isIrreduciblyQuantified_iff]
    intro X _ G hG η η' hsum; rcases h with ⟨hcancel, hpc⟩
    let _ : IsCancelMul (interactionSemigroup I) := hcancel; let _ : Nonempty X := hG.nonempty
    obtain ⟨d, _, π, hπ⟩ := prop_embedding hpc (interactionSemigroup_no_identity I)
    refine (configDigraph_toWCC_eq_iff_configElem_eq hexch hG η η').mpr (hπ (funext fun j ↦ ?_))
    let ψ : interactionSemigroup I →ₙ* Multiplicative ℝ :=
      { toFun := fun m ↦ Multiplicative.ofAdd ((Multiplicative.toAdd (π m j) : ℕ) : ℝ)
        map_mul' := fun a b ↦ by rw [map_mul, Pi.mul_apply, toAdd_mul, Nat.cast_add, ofAdd_add] }
    let ξ : I.mapPhi := (mapPhiEquivSemigroupHom I).symm ψ
    have hψ_eq : mapPhiEquivSemigroupHom I ξ = ψ := (mapPhiEquivSemigroupHom I).apply_symm_apply ψ
    have hsum_j (ζ : X → Fin n) :
        ((Multiplicative.toAdd (π (configElem I ζ) j) : ℕ) : ℝ) =
          Interaction.configSum (ξ : Fin n → ℝ) ζ := by
      rw [← toAdd_mapPhiEquivSemigroupHom_configElem, hψ_eq]; rfl
    exact Multiplicative.toAdd.injective
      (Nat.cast_injective ((hsum_j η).trans ((hsum ξ).trans (hsum_j η').symm)))
end Papers.arxiv_2410_11292

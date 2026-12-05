module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06492.Extensions
import PaperLib.GroupTheory.FiniteAbelian.CyclicCochainCard
import Mathlib.Algebra.Module.PID
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Prüfer Character–Extension Bijection, Stabilizer Isomorphisms, and Random Transition Kernels

Symmetric Pontryagin self-pairings, the terminal Prüfer sequence
$0 \to \mathbb{Z}_p^k \to \mathbb{Q}_p^k \to (\mathbb{Q}_p / \mathbb{Z}_p)^k \to 0$, the
character–extension bijection $\mathrm{Hom}_{\mathbb{Z}_p}(G, (\mathbb{Q}_p / \mathbb{Z}_p)^k)
\simeq \mathrm{Ext}^1_{\mathbb{Z}_p}(G, \mathbb{Z}_p^k)$ with middle-term splitting
$E_\phi \cong \ker(\phi) \times \mathbb{Z}_p^k$, stabilizer group isomorphisms
$\mathrm{Aut}(H, h) \simeq \mathrm{Aut}(G, \phi)$, and the random transition kernels
$d^{*k}$, $d^k$, $\Delta_0^{\mathbb{Z}_p^k}$, and $\delta_0$ from Nikita Lvov, *A Random Walk on
the Category of Finite Abelian $p$-groups* (`arXiv:2408.06492v1`), proved under standard Lean
axioms.

## Main declarations

* **Pontryagin self-duality**: `group0SelfPairing`, `group0SelfPairing_symm_apply_eq`,
  `natCard_surj_eq_natCard_inj`, `nonempty_ker_selfPairing_addEquiv_quot`, `classOf0_ker_le`.
* **Prüfer bijection & splitting**: `terminalPruferExt`, `terminalPruferExt1`,
  `existsUnique_terminalPrufer_diagram`, `terminalPruferPullbackEquiv`,
  `charToExtEquivOfIsAddPGroup`, `charToExtEquiv`, `charToExtEquiv1`,
  `nonempty_pullback_terminalPrufer_linearEquiv`, `midClassK`.
* **Stabilizer isomorphisms**: `AutFixInj`, `AutFixExt`, `autFixInjMulEquivShortExactAuto`,
  `shortExactAutoMulEquivAutFixExt`, `autFixInjMulEquivAutFixExt`,
  `natCard_autFixInj_eq_natCard_autFixExt`.
* **Transition kernels**: `probDkStar`, `probDStar`, `cokerPiSubmodule`, `homPadicPiLinearEquiv`,
  `injective_of_finite_quotient_cokerPiSubmodule`, `probDk`, `probD`, `probDelta0K`, `probDelta0`,
  `probSmallDelta0`, `probDkStar_eq_card_ker_div`, `probDStar_eq_probSmallDelta0`,
  `probSmallDelta0_eq_card_quot_div`, `probSmallDelta0_eq_zero_of_not_le`, `probSmallDelta0_self`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`: Sections 1.1, 1.3, 1.4.1, 2.3 (L2352, L2585, L3108), 3.3.1
(Sublemma L3875, L3994), 3.4, and 3.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function MeasureTheory Set TopologicalSpace

/-! ### 1. Pontryagin Self-Duality Consequences on Finite Abelian $p$-Groups -/

section PontryaginConsequences

private lemma isAddPGroup_addSubgroup {p : ℕ} {A : Type*} [AddCommGroup A]
    (hA : IsAddPGroup p A) (K : AddSubgroup A) : IsAddPGroup p K :=
  fun x ↦ let ⟨m, hm⟩ := hA x.1; ⟨m, Subtype.ext hm⟩

private lemma exists_pow_nsmul_eq_zero_of_finite {p : ℕ} {A : Type*} [AddCommGroup A] [Finite A]
    (hA : IsAddPGroup p A) : ∃ r : ℕ, ∀ a : A, (p ^ r) • a = 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  refine ⟨∑ x : A, (hA x).choose, fun a ↦ ?_⟩
  let m := (hA a).choose
  have hm : (p ^ m) • a = 0 := (hA a).choose_spec
  have hle : m ≤ ∑ x : A, (hA x).choose :=
    Finset.single_le_sum (f := fun x ↦ (hA x).choose) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_comm, mul_nsmul, hm, smul_zero]

private noncomputable def zmodSelfPairing {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ZMod (p ^ m) ≃+ (ZMod (p ^ m) →+ QpModZp p) :=
  (torsionByQpModZpEquivZMod (p := p) m).symm.trans
    (ZMod.addMonoidHomEquivTorsionBy (p ^ m) (QpModZp p)).symm

private lemma zmodSelfPairing_symm_apply_eq {p : ℕ} [Fact p.Prime] (m : ℕ)
    (x y : ZMod (p ^ m)) : zmodSelfPairing m x y = zmodSelfPairing m y x := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  dsimp [zmodSelfPairing]
  rw [ZMod.addMonoidHomEquivTorsionBy_symm_apply_intCast,
    ZMod.addMonoidHomEquivTorsionBy_symm_apply_intCast]
  have hj : (j : ZMod (p ^ m)) = j • (1 : ZMod (p ^ m)) := (zsmul_one j).symm
  have hk : (k : ZMod (p ^ m)) = k • (1 : ZMod (p ^ m)) := (zsmul_one k).symm
  rw [hj, hk, map_zsmul, map_zsmul, AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul,
    ← mul_zsmul, ← mul_zsmul, mul_comm]

private def piDualAddEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] (B : Type*) [AddCommGroup B] :
    (∀ i, G i →+ B) ≃+ ((∀ i, G i) →+ B) where
  toFun ψ := { toFun := fun x ↦ ∑ i, ψ i (x i), map_zero' := by simp,
               map_add' := fun x y ↦ by simp [Finset.sum_add_distrib] }
  invFun Φ i := { toFun := fun g ↦ Φ (Pi.single i g), map_zero' := by simp,
                  map_add' := fun a b ↦ by rw [Pi.single_add, map_add] }
  left_inv ψ := funext fun i ↦ AddMonoidHom.ext fun g ↦ by
    change (∑ j, ψ j (Pi.single i g j)) = ψ i g
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, map_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]
  right_inv Φ := AddMonoidHom.ext fun x ↦ by
    change (∑ i, Φ (Pi.single i (x i))) = Φ x; rw [← map_sum, Finset.univ_sum_single x]
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ Finset.sum_add_distrib

/-- Symmetric Pontryagin self-duality isomorphism `Group0 G ≃+ (Group0 G →+ QpModZp p)`. -/
noncomputable def group0SelfPairing {p : ℕ} [Fact p.Prime] (G : X0 p) :
    Group0 G ≃+ (Group0 G →+ QpModZp p) :=
  let m : Fin (G.part.2.parts.sort (· ≥ ·)).length → ℕ := (G.part.2.parts.sort (· ≥ ·)).get
  (group0EquivPartitionGroup G).trans
    ((AddEquiv.piCongrRight fun i ↦ zmodSelfPairing (p := p) (m i)).trans
      ((piDualAddEquiv (fun i ↦ ZMod (p ^ m i)) (QpModZp p)).trans
        { toFun := fun f ↦ f.comp (group0EquivPartitionGroup G).toAddMonoidHom
          invFun := fun f ↦ f.comp (group0EquivPartitionGroup G).symm.toAddMonoidHom
          left_inv := fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp
          right_inv := fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp
          map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ rfl }))

/-- Symmetry of the canonical Pontryagin self-pairing on `Group0 G`. -/
theorem group0SelfPairing_symm_apply_eq {p : ℕ} [Fact p.Prime] {G : X0 p} (x y : Group0 G) :
    group0SelfPairing G x y = group0SelfPairing G y x := by
  change ∑ i, zmodSelfPairing _ ((group0EquivPartitionGroup G) x i)
      ((group0EquivPartitionGroup G) y i) =
    ∑ i, zmodSelfPairing _ ((group0EquivPartitionGroup G) y i)
      ((group0EquivPartitionGroup G) x i)
  simp only [group0EquivPartitionGroup_apply]
  exact Finset.sum_congr rfl fun i _ ↦ zmodSelfPairing_symm_apply_eq _ (x.val i) (y.val i)

private lemma exists_char_ne_zero_of_ne_zero {p : ℕ} [Fact p.Prime] {A : Type*}
    [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) {a : A} (ha : a ≠ 0) :
    ∃ χ : A →+ QpModZp p, χ a ≠ 0 := by
  obtain ⟨e⟩ := nonempty_addEquiv_group0_classOf0 p A hA
  have hx : e.symm a ≠ 0 := fun h ↦ ha (e.symm.injective (h.trans (map_zero e.symm).symm))
  have hχ : group0SelfPairing (classOf0 p A hA) (e.symm a) ≠ 0 :=
    fun h ↦ hx ((group0SelfPairing _).injective (h.trans (map_zero _).symm))
  have hex : ∃ y, group0SelfPairing (classOf0 p A hA) (e.symm a) y ≠ 0 := by
    by_contra! hall; exact hχ (AddMonoidHom.ext hall)
  obtain ⟨y, hy⟩ := hex
  refine ⟨(group0SelfPairing (classOf0 p A hA) y).comp e.symm.toAddMonoidHom, ?_⟩
  change group0SelfPairing _ y (e.symm a) ≠ 0
  rwa [group0SelfPairing_symm_apply_eq]

private noncomputable def dualAddMonoidHom (p : ℕ) [Fact p.Prime] (A B : Type*)
    [AddCommGroup A] [AddCommGroup B] :
    (A →+ B) →+ ((B →+ QpModZp p) →+ (A →+ QpModZp p)) where
  toFun f := { toFun := fun χ ↦ χ.comp f, map_zero' := by ext; rfl, map_add' := fun _ _ ↦ rfl }
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma dualAddMonoidHom_injective {p : ℕ} [Fact p.Prime] {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Finite B] (hB : IsAddPGroup p B) :
    Injective (dualAddMonoidHom p A B) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ AddMonoidHom.ext fun a ↦ ?_
  by_contra ha
  obtain ⟨χ, hχ⟩ := exists_char_ne_zero_of_ne_zero hB ha
  exact hχ (by rw [show χ (f a) = dualAddMonoidHom p A B f χ a from rfl, hf]; rfl)

private def addMonoidHomCongr {X₁ X₂ Y₁ Y₂ : Type*} [AddCommGroup X₁] [AddCommGroup X₂]
    [AddCommGroup Y₁] [AddCommGroup Y₂] (e₁ : X₁ ≃+ Y₁) (e₂ : X₂ ≃+ Y₂) :
    (X₁ →+ X₂) ≃ (Y₁ →+ Y₂) :=
  ⟨fun F ↦ e₂.toAddMonoidHom.comp (F.comp e₁.symm.toAddMonoidHom),
   fun g ↦ e₂.symm.toAddMonoidHom.comp (g.comp e₁.toAddMonoidHom),
   fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp, fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp⟩

/-- Pontryagin duality swaps surjections and injections between finite additive $p$-groups:
$|\mathrm{Sur}(A, B)| = |\mathrm{Inj}(B, A)|$. -/
theorem natCard_surj_eq_natCard_inj {p : ℕ} [Fact p.Prime] {A B : Type*}
    [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A)
    [AddCommGroup B] [Finite B] (hB : IsAddPGroup p B) :
    Nat.card {f : A →+ B // Surjective f} = Nat.card {g : B →+ A // Injective g} := by
  obtain ⟨eA⟩ := nonempty_charDual_addEquiv A hA
  obtain ⟨eB⟩ := nonempty_charDual_addEquiv B hB
  let trAB := addMonoidHomCongr eB eA
  let trBA := addMonoidHomCongr eA eB
  have : Finite (A →+ B) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite (B →+ A) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite ((B →+ QpModZp p) →+ (A →+ QpModZp p)) := Finite.of_equiv _ trAB.symm
  have : Finite ((A →+ QpModZp p) →+ (B →+ QpModZp p)) := Finite.of_equiv _ trBA.symm
  have hcardEq : Nat.card (A →+ B) = Nat.card ((B →+ QpModZp p) →+ (A →+ QpModZp p)) :=
    (le_antisymm
      (Nat.card_congr trAB ▸ Nat.card_le_card_of_injective _ (dualAddMonoidHom_injective hB))
      (Nat.card_congr trBA ▸ Nat.card_le_card_of_injective _ (dualAddMonoidHom_injective hA))).trans
      (Nat.card_congr trAB.symm)
  have hbijDual : Bijective (dualAddMonoidHom p A B) := by
    classical
    let _ : Fintype (A →+ B) := Fintype.ofFinite _
    let _ : Fintype ((B →+ QpModZp p) →+ (A →+ QpModZp p)) := Fintype.ofFinite _
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨dualAddMonoidHom_injective hB, by simpa only [Nat.card_eq_fintype_card] using hcardEq⟩
  let eHom : (A →+ B) ≃ (B →+ A) := (Equiv.ofBijective _ hbijDual).trans trAB
  refine Nat.card_congr (Equiv.subtypeEquiv eHom fun f ↦ ?_)
  have hinjiff : Injective (eHom f) ↔ Injective (dualAddMonoidHom p A B f) :=
    ⟨fun h x y hxy ↦ eB.injective <| h <| by
      change eA (dualAddMonoidHom p A B f (eB.symm (eB x))) =
        eA (dualAddMonoidHom p A B f (eB.symm (eB y)))
      simp [hxy],
     fun h x y hxy ↦ eB.symm.injective <| h <| eA.injective hxy⟩
  rw [hinjiff]
  refine ⟨fun hsurj ↦ (injective_iff_map_eq_zero _).mpr fun χ hχ ↦ AddMonoidHom.ext fun b ↦ ?_,
    fun hinj b ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj b; exact DFunLike.congr_fun hχ a
  · by_contra hb
    have hQ : IsAddPGroup p (B ⧸ f.range) := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨m, hm⟩ := hB x
      exact ⟨m, by rw [← QuotientAddGroup.mk_nsmul, hm, QuotientAddGroup.mk_zero]⟩
    obtain ⟨ψ, hψ⟩ := exists_char_ne_zero_of_ne_zero hQ
      (fun h ↦ hb ((QuotientAddGroup.eq_zero_iff b).mp h))
    have hχf : dualAddMonoidHom p A B f (ψ.comp (QuotientAddGroup.mk' f.range)) = 0 :=
      AddMonoidHom.ext fun a ↦ by
        change ψ (QuotientAddGroup.mk (f a)) = 0
        rw [(QuotientAddGroup.eq_zero_iff (f a)).mpr (AddMonoidHom.mem_range.mpr ⟨a, rfl⟩),
          map_zero]
    exact hψ (DFunLike.congr_fun (hinj (hχf.trans (map_zero _).symm)) b)

/-- For every `y : Group0 G`, the kernel of `group0SelfPairing G y` is additively isomorphic to
`Group0 G ⧸ AddSubgroup.zmultiples y`. -/
theorem nonempty_ker_selfPairing_addEquiv_quot {p : ℕ} [Fact p.Prime] (G : X0 p) (y : Group0 G) :
    Nonempty (↥(group0SelfPairing G y).ker ≃+ (Group0 G ⧸ AddSubgroup.zmultiples y)) := by
  let Q := Group0 G ⧸ AddSubgroup.zmultiples y
  have hQ : IsAddPGroup p Q := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨m, hm⟩ := isAddPGroup_group0 G x
    exact ⟨m, by rw [← QuotientAddGroup.mk_nsmul, hm, QuotientAddGroup.mk_zero]⟩
  obtain ⟨eQ⟩ := nonempty_charDual_addEquiv Q hQ
  refine ⟨({
    toFun := fun x ↦ QuotientAddGroup.lift (AddSubgroup.zmultiples y) (group0SelfPairing G x.1)
      (by rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker, group0SelfPairing_symm_apply_eq]
          exact x.2)
    invFun := fun ψ ↦
      ⟨(group0SelfPairing G).symm (ψ.comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples y))), by
        rw [AddMonoidHom.mem_ker, ← group0SelfPairing_symm_apply_eq, AddEquiv.apply_symm_apply]
        change ψ (QuotientAddGroup.mk y) = 0
        rw [(QuotientAddGroup.eq_zero_iff y).mpr (AddSubgroup.mem_zmultiples y), map_zero]⟩
    left_inv := fun x ↦ Subtype.ext <| (group0SelfPairing G).injective <|
      AddMonoidHom.ext fun z ↦ by
        change (group0SelfPairing G ((group0SelfPairing G).symm _)) z = _
        rw [AddEquiv.apply_symm_apply]; rfl
    right_inv := fun ψ ↦ AddMonoidHom.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
      change (group0SelfPairing G ((group0SelfPairing G).symm _)) z = _
      rw [AddEquiv.apply_symm_apply]; rfl
    map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
      change group0SelfPairing G (x₁.1 + x₂.1) z = _; rw [map_add]; rfl } :
    ↥(group0SelfPairing G y).ker ≃+ (Q →+ QpModZp p)).trans eQ⟩

/-- The kernel of any character `χ : Group0 G →+ QpModZp p` precedes `G` in `X0 p`. -/
theorem classOf0_ker_le {p : ℕ} [Fact p.Prime] (G : X0 p) (χ : Group0 G →+ QpModZp p)
    (hK : IsAddPGroup p ↥χ.ker) : classOf0 p ↥χ.ker hK ≤ G := by
  let y : Group0 G := (group0SelfPairing G).symm χ
  have hy : group0SelfPairing G y = χ := (group0SelfPairing G).apply_symm_apply χ
  obtain ⟨e₁⟩ := nonempty_addEquiv_group0_classOf0 p ↥χ.ker hK
  have hIso : Nonempty (↥χ.ker ≃+ (Group0 G ⧸ AddSubgroup.zmultiples y)) := by
    rw [← hy]; exact nonempty_ker_selfPairing_addEquiv_quot G y
  obtain ⟨e₂⟩ := hIso
  exact ⟨e₁.symm.toAddMonoidHom.comp
    (e₂.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples y))),
    e₁.symm.surjective.comp (e₂.symm.surjective.comp
      (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples y)))⟩

end PontryaginConsequences

/-! ### 2. Terminal Prüfer Sequence and Character–Extension Bijection -/

section TerminalPrufer

/-- Rank-$1$ terminal Prüfer short exact sequence
$0 \to \mathbb{Z}_p \to \mathbb{Q}_p \to \mathbb{Q}_p / \mathbb{Z}_p \to 0$. -/
noncomputable def terminalPruferExt1 (p : ℕ) [Fact p.Prime] :
    ShortExactExt ℤ_[p] ℤ_[p] ℚ_[p] (QpModZp p) where
  inj := Algebra.linearMap ℤ_[p] ℚ_[p]
  proj := (1 : Submodule ℤ_[p] ℚ_[p]).mkQ
  inj_injective _ _ h := Subtype.ext h
  proj_surjective := Submodule.mkQ_surjective _
  range_eq_ker := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_one, Algebra.linearMap_apply]

/-- Rank-$k$ terminal Prüfer short exact sequence
$0 \to \mathbb{Z}_p^k \to \mathbb{Q}_p^k \to (\mathbb{Q}_p / \mathbb{Z}_p)^k \to 0$. -/
noncomputable def terminalPruferExt (p k : ℕ) [Fact p.Prime] :
    ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) (Fin k → ℚ_[p]) (Fin k → QpModZp p) where
  inj := LinearMap.pi fun i ↦ (Algebra.linearMap ℤ_[p] ℚ_[p]).comp (LinearMap.proj i)
  proj := LinearMap.pi fun i ↦ ((1 : Submodule ℤ_[p] ℚ_[p]).mkQ).comp (LinearMap.proj i)
  inj_injective _ _ huv := funext fun i ↦ Subtype.ext (congr_fun huv i)
  proj_surjective g := ⟨fun i ↦ (Submodule.mkQ_surjective _ (g i)).choose,
    funext fun i ↦ (Submodule.mkQ_surjective _ (g i)).choose_spec⟩
  range_eq_ker := by
    ext w
    simp only [LinearMap.mem_range, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_one, Algebra.linearMap_apply]
    exact ⟨fun ⟨v, hv⟩ i ↦ ⟨v i, hv i⟩, fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

@[simp, grind =] lemma terminalPruferExt1_inj_apply (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    (terminalPruferExt1 p).inj z = (z : ℚ_[p]) := by rfl
@[simp, grind =] lemma terminalPruferExt1_proj_apply (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    (terminalPruferExt1 p).proj x = Submodule.Quotient.mk x := by rfl
@[simp, grind =] lemma terminalPruferExt_inj_apply (p k : ℕ) [Fact p.Prime] (v : Fin k → ℤ_[p])
    (i : Fin k) : (terminalPruferExt p k).inj v i = (v i : ℚ_[p]) := by rfl
@[simp, grind =] lemma terminalPruferExt_proj_apply (p k : ℕ) [Fact p.Prime] (w : Fin k → ℚ_[p])
    (i : Fin k) : (terminalPruferExt p k).proj w i = Submodule.Quotient.mk (w i) := by rfl

private lemma padic_pi_nsmul_inj {p k : ℕ} [Fact p.Prime] {m : ℕ} {u v : Fin k → ℚ_[p]}
    (h : (p ^ m) • u = (p ^ m) • v) : u = v := by
  have hp0 : (p : ℚ_[p]) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  ext i
  have hi : (p : ℚ_[p]) ^ m * u i = (p : ℚ_[p]) ^ m * v i := by
    simpa [nsmul_eq_mul] using congr_fun h i
  exact mul_left_cancel₀ hp0 hi

/-- Universal property of the terminal Prüfer sequence: for any additive $p$-group $G$ and short
exact $\mathbb{Z}_p$-module extension $0 \to \mathbb{Z}_p^k \to H \to G \to 0$, there exists a
unique pair $(\psi, \phi)$ making the morphism into `terminalPruferExt p k` commute. -/
theorem existsUnique_terminalPrufer_diagram {p k : ℕ} [Fact p.Prime] {G H : Type*}
    [AddCommGroup G] [Module ℤ_[p] G] (hG : IsAddPGroup p G)
    [AddCommGroup H] [Module ℤ_[p] H] (S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) H G) :
    ∃! P : (H →ₗ[ℤ_[p]] (Fin k → ℚ_[p])) × (G →ₗ[ℤ_[p]] (Fin k → QpModZp p)),
      P.1.comp S.inj = (terminalPruferExt p k).inj ∧
        (terminalPruferExt p k).proj.comp P.1 = P.2.comp S.proj := by
  classical
  have hex : ∀ x : H, ∃ m : ℕ, ∃ n : Fin k → ℤ_[p], S.inj n = (p ^ m) • x := fun x ↦ by
    obtain ⟨m, hm⟩ := hG (S.proj x)
    obtain ⟨n, hn⟩ := S.exists_inj_of_proj_eq_zero (by rw [map_nsmul, hm])
    exact ⟨m, n, hn⟩
  let ψFun : H → (Fin k → ℚ_[p]) := fun x i ↦
    (((p : ℚ_[p]) ^ (hex x).choose)⁻¹) * (((hex x).choose_spec.choose i : ℤ_[p]) : ℚ_[p])
  have hchar : ∀ (x : H) (m : ℕ) (n : Fin k → ℤ_[p]), S.inj n = (p ^ m) • x →
      (p ^ m) • ψFun x = (terminalPruferExt p k).inj n := by
    intro x m n hmn
    let m₀ := (hex x).choose
    let n₀ := (hex x).choose_spec.choose
    have hn₀ : S.inj n₀ = (p ^ m₀) • x := (hex x).choose_spec.choose_spec
    have hinj_eq : (p ^ m) • n₀ = (p ^ m₀) • n := S.inj_injective <| by
      rw [map_nsmul, map_nsmul, hn₀, hmn, ← mul_nsmul, ← mul_nsmul, mul_comm]
    have hp₀ : (p : ℚ_[p]) ^ m₀ ≠ 0 :=
      pow_ne_zero m₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have h₀ : (p ^ m₀) • ψFun x = (terminalPruferExt p k).inj n₀ := funext fun i ↦ by
      change ((p ^ m₀ : ℕ) : ℚ_[p]) * (((p : ℚ_[p]) ^ m₀)⁻¹ * (n₀ i : ℚ_[p])) = (n₀ i : ℚ_[p])
      rw [Nat.cast_pow, ← mul_assoc, mul_inv_cancel₀ hp₀, one_mul]
    refine padic_pi_nsmul_inj (p := p) (m := m₀) ?_
    rw [← mul_nsmul, mul_comm, mul_nsmul, h₀, ← map_nsmul, hinj_eq, map_nsmul]
  let ψ : H →ₗ[ℤ_[p]] (Fin k → ℚ_[p]) :=
    { toFun := ψFun
      map_add' := fun x y ↦ by
        obtain ⟨m₁, n₁, h₁⟩ := hex x
        obtain ⟨m₂, n₂, h₂⟩ := hex y
        have hxy : S.inj ((p ^ m₂) • n₁ + (p ^ m₁) • n₂) = (p ^ (m₁ + m₂)) • (x + y) := by
          rw [map_add, map_nsmul, map_nsmul, h₁, h₂, ← mul_nsmul, ← mul_nsmul,
            mul_comm (p ^ m₂), pow_add, smul_add]
        refine padic_pi_nsmul_inj (p := p) (m := m₁ + m₂) ?_
        rw [hchar _ _ _ hxy, map_add, map_nsmul, map_nsmul, smul_add, pow_add, mul_nsmul,
          ← hchar x m₁ n₁ h₁, mul_comm (p ^ m₁), mul_nsmul, ← hchar y m₂ n₂ h₂]
      map_smul' := fun c x ↦ by
        obtain ⟨m, n, h⟩ := hex x
        refine padic_pi_nsmul_inj (p := p) (m := m) ?_
        rw [hchar (c • x) m (c • n) (by rw [map_smul, h, smul_comm]), map_smul,
          ← hchar x m n h, smul_comm]; rfl }
  have hψ : ψ.comp S.inj = (terminalPruferExt p k).inj := LinearMap.ext fun n ↦ by
    change ψFun (S.inj n) = (terminalPruferExt p k).inj n
    simpa using hchar (S.inj n) 0 n (by simp)
  have hker : LinearMap.ker S.proj ≤ LinearMap.ker ((terminalPruferExt p k).proj.comp ψ) := by
    rw [← S.range_eq_ker]
    rintro _ ⟨n, rfl⟩
    change (terminalPruferExt p k).proj ((ψ.comp S.inj) n) = 0
    rw [hψ, ShortExactExt.proj_inj]
  let eQ := S.proj.quotKerEquivOfSurjective S.proj_surjective
  let φ : G →ₗ[ℤ_[p]] (Fin k → QpModZp p) :=
    ((LinearMap.ker S.proj).liftQ ((terminalPruferExt p k).proj.comp ψ) hker).comp
      eQ.symm.toLinearMap
  have hφ : (terminalPruferExt p k).proj.comp ψ = φ.comp S.proj := LinearMap.ext fun x ↦ by
    have hmk : eQ.symm (S.proj x) = Submodule.Quotient.mk x := eQ.injective (by simp [eQ])
    simp [φ, hmk]
  refine ⟨(ψ, φ), ⟨hψ, hφ⟩, ?_⟩
  rintro ⟨ψ', φ'⟩ ⟨hψ', hφ'⟩
  dsimp only at hψ' hφ'
  have hψ_eq : ψ' = ψ := LinearMap.ext fun x ↦ by
    obtain ⟨m, n, hn⟩ := hex x
    refine padic_pi_nsmul_inj (p := p) (m := m) ?_
    rw [← map_nsmul, ← map_nsmul, ← hn]
    exact (LinearMap.congr_fun hψ' n).trans (LinearMap.congr_fun hψ n).symm
  subst hψ_eq
  refine Prod.ext rfl (LinearMap.ext fun g ↦ ?_)
  obtain ⟨x, rfl⟩ := S.proj_surjective g
  exact (LinearMap.congr_fun hφ' x).symm.trans (LinearMap.congr_fun hφ x)

/-- Any commutative morphism `(ψ, φ)` from `S` into `terminalPruferExt p k` induces a Baer
equivalence `ShortExactEquiv S ((terminalPruferExt p k).pullbackLinear φ)`. -/
noncomputable def terminalPruferPullbackEquiv {p k : ℕ} [Fact p.Prime] {G H : Type*}
    [AddCommGroup G] [Module ℤ_[p] G] [AddCommGroup H] [Module ℤ_[p] H]
    (S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) H G)
    (ψ : H →ₗ[ℤ_[p]] (Fin k → ℚ_[p])) (φ : G →ₗ[ℤ_[p]] (Fin k → QpModZp p))
    (hψ : ψ.comp S.inj = (terminalPruferExt p k).inj)
    (hφ : (terminalPruferExt p k).proj.comp ψ = φ.comp S.proj) :
    ShortExactEquiv S ((terminalPruferExt p k).pullbackLinear φ) := by
  let f : H →ₗ[ℤ_[p]] ↥((terminalPruferExt p k).pullbackSubmodule φ) :=
    { toFun := fun x ↦ ⟨(S.proj x, ψ x),
        ShortExactExt.mem_pullbackSubmodule.mpr (LinearMap.congr_fun hφ x)⟩
      map_add' := fun x y ↦ Subtype.ext (Prod.ext (map_add S.proj x y) (map_add ψ x y))
      map_smul' := fun c x ↦ Subtype.ext (Prod.ext (map_smul S.proj c x) (map_smul ψ c x)) }
  have hinj : Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    obtain ⟨n, rfl⟩ := S.exists_inj_of_proj_eq_zero (congr_arg (fun z ↦ z.1.1) hx)
    have hn0 : (terminalPruferExt p k).inj n = 0 :=
      (LinearMap.congr_fun hψ n).symm.trans (congr_arg (fun z ↦ z.1.2) hx)
    rw [(terminalPruferExt p k).inj_injective (hn0.trans (map_zero _).symm), map_zero]
  have hsurj : Surjective f := by
    rintro ⟨⟨g, w⟩, hgw⟩
    have hgw' : (terminalPruferExt p k).proj w = φ g := ShortExactExt.mem_pullbackSubmodule.mp hgw
    obtain ⟨x₀, rfl⟩ := S.proj_surjective g
    have hw0 : (terminalPruferExt p k).proj (w - ψ x₀) = 0 := by
      have hφx : (terminalPruferExt p k).proj (ψ x₀) = φ (S.proj x₀) := LinearMap.congr_fun hφ x₀
      rw [map_sub, hgw', hφx, sub_self]
    obtain ⟨n, hn⟩ := (terminalPruferExt p k).exists_inj_of_proj_eq_zero hw0
    refine ⟨x₀ + S.inj n, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change S.proj (x₀ + S.inj n) = S.proj x₀; rw [map_add, S.proj_inj, add_zero]
    · change ψ (x₀ + S.inj n) = w
      rw [map_add, show ψ (S.inj n) = (terminalPruferExt p k).inj n from LinearMap.congr_fun hψ n,
        hn, add_sub_cancel]
  exact
    { equiv := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
      comp_inj := LinearMap.ext fun n ↦ Subtype.ext <| by
        rw [ShortExactExt.coe_pullbackLinear_inj]
        exact Prod.ext (S.proj_inj n) (LinearMap.congr_fun hψ n)
      proj_comp := LinearMap.ext fun _ ↦ ShortExactExt.pullbackLinear_proj_apply _ φ _ }

/-- Bijection between $\mathrm{Hom}_{\mathbb{Z}_p}(G, (\mathbb{Q}_p / \mathbb{Z}_p)^k)$ and
$\mathrm{Ext}^1_{\mathbb{Z}_p}(G, \mathbb{Z}_p^k)$ for any additive $p$-group $G$. -/
noncomputable def charToExtEquivOfIsAddPGroup {p : ℕ} (k : ℕ) [Fact p.Prime] {G : Type*}
    [AddCommGroup G] [Module ℤ_[p] G] (hG : IsAddPGroup p G) :
    (G →ₗ[ℤ_[p]] (Fin k → QpModZp p)) ≃ ExtClass ℤ_[p] (Fin k → ℤ_[p]) G :=
  Equiv.ofBijective (fun φ ↦ ((terminalPruferExt p k).pullbackLinear φ).extClass) ⟨by
    intro φ₁ φ₂ hEq
    obtain ⟨e⟩ := (extClass_eq_iff _ _).mp hEq
    let S₁ := (terminalPruferExt p k).pullbackLinear φ₁
    let S₂ := (terminalPruferExt p k).pullbackLinear φ₂
    let ψ₁ : ↥((terminalPruferExt p k).pullbackSubmodule φ₁) →ₗ[ℤ_[p]] (Fin k → ℚ_[p]) :=
      (LinearMap.snd ℤ_[p] G (Fin k → ℚ_[p])).comp
        ((terminalPruferExt p k).pullbackSubmodule φ₁).subtype
    let ψ₂ : ↥((terminalPruferExt p k).pullbackSubmodule φ₂) →ₗ[ℤ_[p]] (Fin k → ℚ_[p]) :=
      (LinearMap.snd ℤ_[p] G (Fin k → ℚ_[p])).comp
        ((terminalPruferExt p k).pullbackSubmodule φ₂).subtype
    have h₁ : (ψ₁, φ₁).1.comp S₁.inj = (terminalPruferExt p k).inj ∧
        (terminalPruferExt p k).proj.comp (ψ₁, φ₁).1 = (ψ₁, φ₁).2.comp S₁.proj :=
      ⟨LinearMap.ext fun n ↦ congr_arg Prod.snd (ShortExactExt.coe_pullbackLinear_inj _ φ₁ n),
       LinearMap.ext fun x ↦ (ShortExactExt.mem_pullbackSubmodule.mp x.2).trans
         (congr_arg φ₁ (ShortExactExt.pullbackLinear_proj_apply _ φ₁ x).symm)⟩
    have h₂ : (ψ₂.comp e.equiv.toLinearMap, φ₂).1.comp S₁.inj = (terminalPruferExt p k).inj ∧
        (terminalPruferExt p k).proj.comp (ψ₂.comp e.equiv.toLinearMap, φ₂).1 =
          (ψ₂.comp e.equiv.toLinearMap, φ₂).2.comp S₁.proj :=
      ⟨by change (ψ₂.comp e.equiv.toLinearMap).comp S₁.inj = _
          rw [LinearMap.comp_assoc, e.comp_inj]
          exact LinearMap.ext fun n ↦
            congr_arg Prod.snd (ShortExactExt.coe_pullbackLinear_inj _ φ₂ n),
       LinearMap.ext fun x ↦ (ShortExactExt.mem_pullbackSubmodule.mp (e.equiv x).2).trans
         ((congr_arg φ₂ (ShortExactExt.pullbackLinear_proj_apply _ φ₂ (e.equiv x)).symm).trans
           (congr_arg φ₂ (e.proj_equiv x)))⟩
    exact congr_arg Prod.snd ((existsUnique_terminalPrufer_diagram hG S₁).unique h₁ h₂),
    fun c ↦ by
      obtain ⟨⟨ψ, φ⟩, ⟨hψ, hφ⟩, _⟩ := existsUnique_terminalPrufer_diagram hG c.shortExact
      exact ⟨φ, ((extClass_eq_iff _ _).mpr
        ⟨(terminalPruferPullbackEquiv c.shortExact ψ φ hψ hφ).symm⟩).trans
        c.shortExact_extClass⟩⟩

@[simp, grind =]
lemma charToExtEquivOfIsAddPGroup_apply {p : ℕ} (k : ℕ) [Fact p.Prime] {G : Type*}
    [AddCommGroup G] [Module ℤ_[p] G] (hG : IsAddPGroup p G)
    (φ : G →ₗ[ℤ_[p]] (Fin k → QpModZp p)) :
    charToExtEquivOfIsAddPGroup k hG φ = ((terminalPruferExt p k).pullbackLinear φ).extClass := by
  rfl

/-- Canonical bijection between $\mathrm{Hom}_{\mathbb{Z}_p}(\mathrm{Group0}\,G,
(\mathbb{Q}_p / \mathbb{Z}_p)^k)$ and $\mathrm{Ext}^1_{\mathbb{Z}_p}(\mathrm{Group0}\,G,
\mathbb{Z}_p^k)$. -/
noncomputable def charToExtEquiv (p k : ℕ) [Fact p.Prime] (G : X0 p) :
    (Group0 G →ₗ[ℤ_[p]] (Fin k → QpModZp p)) ≃ ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) :=
  charToExtEquivOfIsAddPGroup k (isAddPGroup_group0 G)

lemma charToExtEquiv_def (p k : ℕ) [Fact p.Prime] (G : X0 p) :
    charToExtEquiv p k G = charToExtEquivOfIsAddPGroup k (isAddPGroup_group0 G) := by rfl

@[simp, grind =]
lemma charToExtEquiv_apply (p k : ℕ) [Fact p.Prime] (G : X0 p)
    (φ : Group0 G →ₗ[ℤ_[p]] (Fin k → QpModZp p)) :
    charToExtEquiv p k G φ = ((terminalPruferExt p k).pullbackLinear φ).extClass := by rfl

private def shortExactMapLeft {R N₁ N₂ E G : Type*} [CommRing R]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup E] [Module R E] [AddCommGroup G] [Module R G]
    (eN : N₁ ≃ₗ[R] N₂) (S : ShortExactExt R N₁ E G) : ShortExactExt R N₂ E G where
  inj := S.inj.comp eN.symm.toLinearMap
  proj := S.proj
  inj_injective := S.inj_injective.comp eN.symm.injective
  proj_surjective := S.proj_surjective
  range_eq_ker := by
    rw [← S.range_eq_ker]; ext x
    exact ⟨fun ⟨n₂, h⟩ ↦ ⟨eN.symm n₂, h⟩, fun ⟨n₁, h⟩ ↦ ⟨eN n₁, by simpa using h⟩⟩

/-- Rank-$1$ bijection between $\mathrm{Hom}_{\mathbb{Z}_p}(\mathrm{Group0}\,G,
\mathbb{Q}_p / \mathbb{Z}_p)$ and $\mathrm{Ext}^1_{\mathbb{Z}_p}(\mathrm{Group0}\,G,
\mathbb{Z}_p)$ via pullback of `terminalPruferExt1 p`. -/
noncomputable def charToExtEquiv1 (p : ℕ) [Fact p.Prime] (G : X0 p) :
    (Group0 G →ₗ[ℤ_[p]] QpModZp p) ≃ ExtClass ℤ_[p] ℤ_[p] (Group0 G) :=
  let eN := LinearEquiv.funUnique (Fin 1) ℤ_[p] ℤ_[p]
  let eE := LinearEquiv.funUnique (Fin 1) ℤ_[p] ℚ_[p]
  let eQ := LinearEquiv.funUnique (Fin 1) ℤ_[p] (QpModZp p)
  have hrel : ∀ φ : Group0 G →ₗ[ℤ_[p]] QpModZp p,
      (shortExactMapLeft eN.symm ((terminalPruferExt1 p).pullbackLinear φ)).extClass =
        charToExtEquiv p 1 G (eQ.symm.toLinearMap.comp φ) := fun φ ↦ by
    rw [charToExtEquiv_apply, extClass_eq_iff]
    exact ⟨{
      equiv :=
        { toFun := fun y ↦ ⟨(y.1.1, eE.symm y.1.2), by
            have hy := ShortExactExt.mem_pullbackSubmodule.mp y.2
            exact ShortExactExt.mem_pullbackSubmodule.mpr (funext fun i ↦ by fin_cases i; exact hy)⟩
          invFun := fun x ↦ ⟨(x.1.1, eE x.1.2),
            ShortExactExt.mem_pullbackSubmodule.mpr
              (congr_fun (ShortExactExt.mem_pullbackSubmodule.mp x.2) 0)⟩
          left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
          right_inv := fun _ ↦ Subtype.ext <| Prod.ext rfl <| funext fun i ↦ by fin_cases i; rfl
          map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl rfl) }
      comp_inj := LinearMap.ext fun v ↦ Subtype.ext <| by
        simpa [shortExactMapLeft, ShortExactExt.coe_pullbackLinear_inj] using
          funext fun i : Fin 1 ↦ by fin_cases i; rfl
      proj_comp := LinearMap.ext fun y ↦ by simp [shortExactMapLeft] }⟩
  Equiv.ofBijective (fun φ ↦ ((terminalPruferExt1 p).pullbackLinear φ).extClass) ⟨fun φ₁ φ₂ h ↦ by
    obtain ⟨e⟩ := (extClass_eq_iff _ _).mp h
    have hEq : charToExtEquiv p 1 G (eQ.symm.toLinearMap.comp φ₁) =
        charToExtEquiv p 1 G (eQ.symm.toLinearMap.comp φ₂) := by
      rw [← hrel φ₁, ← hrel φ₂, extClass_eq_iff]
      exact ⟨{ equiv := e.equiv
               comp_inj := LinearMap.ext fun v ↦ e.equiv_inj (eN v)
               proj_comp := e.proj_comp }⟩
    have hcomp := (charToExtEquiv p 1 G).injective hEq
    exact LinearMap.ext fun g ↦ congr_fun (LinearMap.congr_fun hcomp g) 0,
    fun c ↦ by
      let S' := shortExactMapLeft eN.symm c.shortExact
      obtain ⟨ψ, hψ⟩ := (charToExtEquiv p 1 G).surjective S'.extClass
      let φ : Group0 G →ₗ[ℤ_[p]] QpModZp p := eQ.toLinearMap.comp ψ
      have hψφ : eQ.symm.toLinearMap.comp φ = ψ :=
        LinearMap.ext fun g ↦ funext fun i ↦ by fin_cases i; rfl
      have hEq : (shortExactMapLeft eN.symm ((terminalPruferExt1 p).pullbackLinear φ)).extClass =
          S'.extClass := (hrel φ).trans (hψφ ▸ hψ)
      obtain ⟨e⟩ := (extClass_eq_iff _ _).mp hEq
      refine ⟨φ, ((extClass_eq_iff _ c.shortExact).mpr ⟨{
        equiv := e.equiv
        comp_inj := LinearMap.ext fun z ↦ by
          have hz := e.equiv_inj (eN.symm z)
          change e.equiv (((terminalPruferExt1 p).pullbackLinear φ).inj (eN (eN.symm z))) =
            c.shortExact.inj (eN (eN.symm z)) at hz
          rwa [eN.apply_symm_apply] at hz
        proj_comp := e.proj_comp }⟩).trans c.shortExact_extClass⟩⟩

@[simp, grind =]
lemma charToExtEquiv1_apply (p : ℕ) [Fact p.Prime] (G : X0 p) (φ : Group0 G →ₗ[ℤ_[p]] QpModZp p) :
    charToExtEquiv1 p G φ = ((terminalPruferExt1 p).pullbackLinear φ).extClass := by rfl

instance instFiniteExtClassPadicPi {p k : ℕ} [Fact p.Prime] (G : X0 p) :
    Finite (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) := by
  have hp : p.Prime := Fact.out
  have : Finite (Group0 G →ₗ[ℤ_[p]] (Fin k → QpModZp p)) := Nat.finite_of_card_ne_zero <| by
    rw [natCard_padicLinearMap_pi_qpModZp (Group0 G) (isAddPGroup_group0 G) k, natCard_group0 hp G]
    exact pow_ne_zero k (pow_ne_zero _ hp.ne_zero)
  exact Finite.of_equiv _ (charToExtEquiv p k G)

instance instFiniteExtClassPadic1 {p : ℕ} [Fact p.Prime] (G : X0 p) :
    Finite (ExtClass ℤ_[p] ℤ_[p] (Group0 G)) := by
  have hp : p.Prime := Fact.out
  have : Finite (Group0 G →ₗ[ℤ_[p]] QpModZp p) := Nat.finite_of_card_ne_zero <| by
    rw [natCard_padicLinearMap_qpModZp (Group0 G) (isAddPGroup_group0 G), natCard_group0 hp G]
    exact pow_ne_zero _ hp.ne_zero
  exact Finite.of_equiv _ (charToExtEquiv1 p G)

/-- For every `G : X0 p` and $k \in \mathbb{N}$,
$|\mathrm{Ext}^1_{\mathbb{Z}_p}(\mathrm{Group0}\,G, \mathbb{Z}_p^k)| = |\mathrm{Group0}\,G|^k$. -/
theorem natCard_extClass_padic_pi {p k : ℕ} [Fact p.Prime] (G : X0 p) :
    Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) = (Nat.card (Group0 G)) ^ k := by
  rw [← Nat.card_congr (charToExtEquiv p k G),
    natCard_padicLinearMap_pi_qpModZp (Group0 G) (isAddPGroup_group0 G) k]

private lemma nonempty_linearEquiv_pi_of_pow_smul_mem {p k : ℕ} [Fact p.Prime] (r : ℕ)
    (L : Submodule ℤ_[p] (Fin k → ℤ_[p]))
    (hL : ∀ v : Fin k → ℤ_[p], ((p : ℤ_[p]) ^ r) • v ∈ L) :
    Nonempty (L ≃ₗ[ℤ_[p]] (Fin k → ℤ_[p])) := by
  let inc : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] L :=
    { toFun := fun v ↦ ⟨((p : ℤ_[p]) ^ r) • v, hL v⟩
      map_add' := fun u v ↦ Subtype.ext (smul_add _ u v)
      map_smul' := fun c v ↦ Subtype.ext (smul_comm _ c v) }
  have hinc_inj : Injective inc := by
    have hpz : (p : ℤ_[p]) ^ r ≠ 0 :=
      pow_ne_zero r (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    intro u v h; refine funext fun i ↦ ?_
    have hi : (p : ℤ_[p]) ^ r * u i = (p : ℤ_[p]) ^ r * v i :=
      congr_fun (congr_arg Subtype.val h) i
    exact mul_left_cancel₀ hpz hi
  let bStd := Pi.basisFun ℤ_[p] (Fin k)
  obtain ⟨n, bL⟩ := Submodule.basisOfPid bStd L
  have : Module.Free ℤ_[p] L := Module.Free.of_basis bL
  have : Module.Finite ℤ_[p] L := Module.Finite.of_basis bL
  have hn_eq : Module.finrank ℤ_[p] L = n := by
    rw [Module.finrank_eq_card_basis bL, Fintype.card_fin]
  have hk_eq : Module.finrank ℤ_[p] (Fin k → ℤ_[p]) = k := by
    rw [Module.finrank_eq_card_basis bStd, Fintype.card_fin]
  have hnk : n = k := le_antisymm
    (calc n = Module.finrank ℤ_[p] L := hn_eq.symm
      _ ≤ Module.finrank ℤ_[p] (Fin k → ℤ_[p]) :=
        LinearMap.finrank_le_finrank_of_injective L.subtype_injective
      _ = k := hk_eq)
    (calc k = Module.finrank ℤ_[p] (Fin k → ℤ_[p]) := hk_eq.symm
      _ ≤ Module.finrank ℤ_[p] L := LinearMap.finrank_le_finrank_of_injective hinc_inj
      _ = n := hn_eq)
  exact ⟨(bL.reindex (finCongr hnk)).equivFun⟩

/-- Middle-term splitting of the Prüfer pullback: for any finite additive $p$-group $G$ and
$\phi : G \to_{\mathbb{Z}_p} (\mathbb{Q}_p / \mathbb{Z}_p)^k$, the fiber product
`((terminalPruferExt p k).pullbackSubmodule φ)` is $\mathbb{Z}_p$-linearly isomorphic to
$\ker(\phi) \times \mathbb{Z}_p^k$. -/
theorem nonempty_pullback_terminalPrufer_linearEquiv {p k : ℕ} [Fact p.Prime] {G : Type*}
    [AddCommGroup G] [Module ℤ_[p] G] [Finite G] (hG : IsAddPGroup p G)
    (φ : G →ₗ[ℤ_[p]] (Fin k → QpModZp p)) :
    Nonempty (↥((terminalPruferExt p k).pullbackSubmodule φ) ≃ₗ[ℤ_[p]]
      ↥(LinearMap.ker φ) × (Fin k → ℤ_[p])) := by
  obtain ⟨r, hpr⟩ := exists_pow_nsmul_eq_zero_of_finite hG
  let P := (terminalPruferExt p k).pullbackSubmodule φ
  let ψ : P →ₗ[ℤ_[p]] (Fin k → ℚ_[p]) :=
    (LinearMap.snd ℤ_[p] G (Fin k → ℚ_[p])).comp P.subtype
  let eKer : ↥(LinearMap.ker ψ) ≃ₗ[ℤ_[p]] ↥(LinearMap.ker φ) :=
    { toFun := fun x ↦ ⟨x.1.1.1, by
        have hw0 : x.1.1.2 = 0 := x.2
        have hmem := ShortExactExt.mem_pullbackSubmodule.mp x.1.2
        rw [hw0, map_zero] at hmem; exact LinearMap.mem_ker.mpr hmem.symm⟩
      invFun := fun g ↦ ⟨⟨(g.1, 0), by
        rw [ShortExactExt.mem_pullbackSubmodule, map_zero, LinearMap.mem_ker.mp g.2]⟩, rfl⟩
      left_inv := fun ⟨⟨⟨g, w⟩, hgw⟩, hw⟩ ↦ by change w = 0 at hw; subst hw; rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hmul_mem : ∀ w ∈ LinearMap.range ψ, ∀ i : Fin k, ‖((p : ℚ_[p]) ^ r) * w i‖ ≤ 1 := by
    rintro w ⟨x, rfl⟩ i
    have hproj : (terminalPruferExt p k).proj ((p ^ r) • ψ x) = 0 := by
      have hx := ShortExactExt.mem_pullbackSubmodule.mp x.2
      change (terminalPruferExt p k).proj ((p ^ r) • x.1.2) = 0
      rw [map_nsmul, hx, ← map_nsmul, hpr, map_zero]
    have hi := congr_fun hproj i
    rw [terminalPruferExt_proj_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero,
      mem_one_submodule_padic_iff] at hi
    simpa [nsmul_eq_mul] using hi
  let mulPow : ↥(LinearMap.range ψ) →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
    { toFun := fun w i ↦ ⟨((p : ℚ_[p]) ^ r) * w.1 i, hmul_mem w.1 w.2 i⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c w ↦ funext fun i ↦ Subtype.ext (by
        change ((p : ℚ_[p]) ^ r) * ((c : ℚ_[p]) * w.1 i) =
          (c : ℚ_[p]) * (((p : ℚ_[p]) ^ r) * w.1 i); ring) }
  have hp0 : (p : ℚ_[p]) ^ r ≠ 0 :=
    pow_ne_zero r (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hmul_inj : Injective mulPow := fun _ _ h ↦ Subtype.ext <| funext fun i ↦
    mul_left_cancel₀ hp0 (congr_arg Subtype.val (congr_fun h i))
  obtain ⟨eL⟩ := nonempty_linearEquiv_pi_of_pow_smul_mem r (LinearMap.range mulPow) fun v ↦
    ⟨⟨(terminalPruferExt p k).inj v, ⟨⟨(0, (terminalPruferExt p k).inj v),
      ShortExactExt.mem_pullbackSubmodule.mpr (by rw [ShortExactExt.proj_inj, map_zero])⟩, rfl⟩⟩,
      funext fun i ↦ Subtype.ext (by
        change ((p : ℚ_[p]) ^ r) * (v i : ℚ_[p]) = (((p : ℤ_[p]) ^ r * v i : ℤ_[p]) : ℚ_[p])
        push_cast; rfl)⟩
  let eRange : ↥(LinearMap.range ψ) ≃ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
    (LinearEquiv.ofInjective mulPow hmul_inj).trans eL
  let π : P →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) := eRange.toLinearMap.comp ψ.rangeRestrict
  have hπ_surj : Surjective π := eRange.surjective.comp ψ.surjective_rangeRestrict
  let bStd := Pi.basisFun ℤ_[p] (Fin k)
  let σ : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] P := bStd.constr ℤ_[p] fun i ↦ (hπ_surj (bStd i)).choose
  have hcomp : π.comp σ = LinearMap.id := bStd.ext fun i ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change π (bStd.constr ℤ_[p] (fun j ↦ (hπ_surj (bStd j)).choose) (bStd i)) = bStd i
    rw [Module.Basis.constr_basis]
    exact (hπ_surj (bStd i)).choose_spec
  have hπσ : ∀ v, π (σ v) = v := fun v ↦ LinearMap.congr_fun hcomp v
  have hkerπ : ∀ x : P, x - σ (π x) ∈ LinearMap.ker ψ := fun x ↦ by
    have h0 : π (x - σ (π x)) = 0 := by rw [map_sub, hπσ, sub_self]
    have hrr := eRange.injective (h0.trans (map_zero eRange).symm)
    exact LinearMap.mem_ker.mpr (congr_arg Subtype.val hrr)
  let eSplit : P ≃ₗ[ℤ_[p]] ↥(LinearMap.ker ψ) × (Fin k → ℤ_[p]) :=
    { toFun := fun x ↦ (⟨x - σ (π x), hkerπ x⟩, π x)
      invFun := fun p ↦ p.1.1 + σ p.2
      left_inv := fun _ ↦ by simp
      right_inv := fun ⟨⟨z, hz⟩, v⟩ ↦ by
        have hπz : π z = 0 := by change eRange ⟨ψ z, _⟩ = 0; have hz0 : ψ z = 0 := hz; simp [hz0]
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (z + σ v) - σ (π (z + σ v)) = z; simp [hπz, hπσ]
        · change π (z + σ v) = v; simp [hπz, hπσ]
      map_add' := fun x y ↦ Prod.ext (Subtype.ext <| by simp; abel) (map_add π x y)
      map_smul' := fun c x ↦ Prod.ext (Subtype.ext <| by simp [smul_sub]) (map_smul π c x) }
  exact ⟨eSplit.trans (eKer.prodCongr (LinearEquiv.refl ℤ_[p] (Fin k → ℤ_[p])))⟩

private lemma nonempty_pullback_terminalPrufer_linearEquiv_groupK {p k : ℕ} [Fact p.Prime]
    (G : X0 p) (φ : Group0 G →ₗ[ℤ_[p]] (Fin k → QpModZp p))
    (hK : IsAddPGroup p ↥(LinearMap.ker φ) :=
      fun x ↦ let ⟨m, hm⟩ := isAddPGroup_group0 G x.1; ⟨m, Subtype.ext hm⟩) :
    Nonempty (↥((terminalPruferExt p k).pullbackSubmodule φ) ≃ₗ[ℤ_[p]]
      GroupK (⟨classOf0 p ↥(LinearMap.ker φ) hK⟩ : Xk p k)) := by
  obtain ⟨ePull⟩ := nonempty_pullback_terminalPrufer_linearEquiv (isAddPGroup_group0 G) φ
  obtain ⟨eKerAdd⟩ := nonempty_addEquiv_group0_classOf0 p ↥(LinearMap.ker φ) hK
  let eKerLin := (padicLinearEquivEquivAddEquiv (isAddPGroup_group0 _)).symm eKerAdd
  exact ⟨ePull.trans (eKerLin.symm.prodCongr (LinearEquiv.refl ℤ_[p] (Fin k → ℤ_[p])))⟩

/-- Every extension carrier `c.Carrier` for `c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)` is a
finitely generated $\mathbb{Z}_p$-module of $\mathbb{Q}_p$-rank $k$. -/
theorem isFGPadicModuleOfRank_extCarrier {p k : ℕ} [Fact p.Prime] {G : X0 p}
    (c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) :
    IsFGPadicModuleOfRank p k c.Carrier := by
  let φ := (charToExtEquiv p k G).symm c
  have hEq : c.shortExact.extClass = ((terminalPruferExt p k).pullbackLinear φ).extClass := by
    rw [c.shortExact_extClass, ← charToExtEquiv_apply, Equiv.apply_symm_apply]
  obtain ⟨eS⟩ := (extClass_eq_iff _ _).mp hEq
  obtain ⟨eK⟩ := nonempty_pullback_terminalPrufer_linearEquiv_groupK G φ
  exact (isFGPadicModuleOfRank_congr (eS.equiv.trans eK)).mpr (isFGPadicModuleOfRank_groupK _)

/-- Isomorphism class in `Xk p k` of the middle $\mathbb{Z}_p$-module of `c`. -/
noncomputable def midClassK (p k : ℕ) [Fact p.Prime] (G : X0 p)
    (c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) : Xk p k :=
  classOfK p k c.Carrier (isFGPadicModuleOfRank_extCarrier c)

lemma midClassK_def (p k : ℕ) [Fact p.Prime] (G : X0 p)
    (c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) :
    midClassK p k G c = classOfK p k c.Carrier (isFGPadicModuleOfRank_extCarrier c) := by rfl

/-- Baer-equivalent extensions of `Group0 G` by $\mathbb{Z}_p^k$ have equal `midClassK`. -/
theorem midClassK_eq_of_shortExactEquiv {p k : ℕ} [Fact p.Prime] {G : X0 p} {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℤ_[p] E₁] [AddCommGroup E₂] [Module ℤ_[p] E₂]
    {S₁ : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) E₁ (Group0 G)}
    {S₂ : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) E₂ (Group0 G)}
    (e : ShortExactEquiv S₁ S₂) :
    midClassK p k G S₁.extClass = midClassK p k G S₂.extClass :=
  congr_arg (midClassK p k G) ((extClass_eq_iff S₁ S₂).mpr ⟨e⟩)

/-- `midClassK p k G S.extClass = H` iff $E \simeq_{\mathbb{Z}_p} \mathrm{GroupK}\,H$. -/
theorem midClassK_extClass {p k : ℕ} [Fact p.Prime] {G : X0 p} {E : Type*}
    [AddCommGroup E] [Module ℤ_[p] E]
    (S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) E (Group0 G)) (H : Xk p k) :
    midClassK p k G S.extClass = H ↔ Nonempty (E ≃ₗ[ℤ_[p]] GroupK H) := by
  obtain ⟨eCarrier⟩ := (extClass_eq_iff S.extClass.shortExact S).mp S.extClass.shortExact_extClass
  obtain ⟨eMid⟩ := nonempty_linearEquiv_groupK_classOfK p k S.extClass.Carrier
    (isFGPadicModuleOfRank_extCarrier S.extClass)
  exact ⟨fun h ↦ h ▸ ⟨eCarrier.equiv.symm.trans eMid.symm⟩, fun ⟨eEH⟩ ↦
    (existsUnique_xk_linearEquiv (isFGPadicModuleOfRank_extCarrier S.extClass)).unique
      ⟨eMid.symm⟩ ⟨eCarrier.equiv.trans eEH⟩⟩

/-- Under `charToExtEquiv`, the torsion class of `midClassK` equals the class of $\ker(\phi)$. -/
@[grind =]
theorem midClassK_charToExtEquiv_tors {p k : ℕ} [Fact p.Prime] (G : X0 p)
    (φ : Group0 G →ₗ[ℤ_[p]] (Fin k → QpModZp p))
    (hK : IsAddPGroup p ↥(LinearMap.ker φ) :=
      fun x ↦ let ⟨m, hm⟩ := isAddPGroup_group0 G x.1; ⟨m, Subtype.ext hm⟩) :
    (midClassK p k G (charToExtEquiv p k G φ)).tors = classOf0 p ↥(LinearMap.ker φ) hK :=
  congr_arg Xk.tors <| (midClassK_extClass ((terminalPruferExt p k).pullbackLinear φ) _).mpr
    (nonempty_pullback_terminalPrufer_linearEquiv_groupK G φ hK)

end TerminalPrufer

/-! ### 3. Automorphism Action on Extension Classes and Stabilizer Isomorphisms -/

section Stabilizers

/-- Pulling back an extension class along `LinearMap.id` acts as the identity. -/
@[simp, grind =]
theorem ExtClass.pullback_id {R N G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup G] [Module R G] (c : ExtClass R N G) :
    ExtClass.pullback (LinearMap.id : G →ₗ[R] G) c = c := by
  let S := c.shortExact
  rw [← c.shortExact_extClass, ExtClass.pullback_extClass, extClass_eq_iff]
  exact ⟨{
    equiv :=
      { toFun := fun p ↦ p.1.2
        invFun := fun y ↦ ⟨(S.proj y, y), ShortExactExt.mem_pullbackSubmodule.mpr rfl⟩
        left_inv := fun ⟨⟨g, y⟩, h⟩ ↦ Subtype.ext <| Prod.ext
          (ShortExactExt.mem_pullbackSubmodule.mp h) rfl
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    comp_inj := LinearMap.ext fun n ↦
      congr_arg Prod.snd (ShortExactExt.coe_pullbackLinear_inj S _ n)
    proj_comp := LinearMap.ext fun p ↦
      (ShortExactExt.mem_pullbackSubmodule.mp p.2).trans
        (ShortExactExt.pullbackLinear_proj_apply S _ p).symm }⟩

/-- Contravariant composition law for `ExtClass.pullback`. -/
theorem ExtClass.pullback_comp {R N G₁ G₂ G₃ : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup G₁] [Module R G₁]
    [AddCommGroup G₂] [Module R G₂] [AddCommGroup G₃] [Module R G₃]
    (f : G₂ →ₗ[R] G₃) (g : G₁ →ₗ[R] G₂) (c : ExtClass R N G₃) :
    ExtClass.pullback (f.comp g) c = ExtClass.pullback g (ExtClass.pullback f c) := by
  let S := c.shortExact
  rw [← c.shortExact_extClass, ExtClass.pullback_extClass, ExtClass.pullback_extClass,
    ExtClass.pullback_extClass, extClass_eq_iff]
  exact ⟨{
    equiv :=
      { toFun := fun x ↦
          have hx : S.proj x.1.2 = f (g x.1.1) := ShortExactExt.mem_pullbackSubmodule.mp x.2
          ⟨(x.1.1, ⟨(g x.1.1, x.1.2), ShortExactExt.mem_pullbackSubmodule.mpr hx⟩),
            ShortExactExt.mem_pullbackSubmodule.mpr
              (ShortExactExt.pullbackLinear_proj_apply S f _)⟩
        invFun := fun y ↦
          have hy₁ : S.proj y.1.2.1.2 = f y.1.2.1.1 :=
            ShortExactExt.mem_pullbackSubmodule.mp y.1.2.2
          have hy₂ : (S.pullbackLinear f).proj y.1.2 = g y.1.1 :=
            ShortExactExt.mem_pullbackSubmodule.mp y.2
          ⟨(y.1.1, y.1.2.1.2), ShortExactExt.mem_pullbackSubmodule.mpr <|
            hy₁.trans (congr_arg f ((ShortExactExt.pullbackLinear_proj_apply S f y.1.2).symm.trans
              hy₂))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨g₁, ⟨⟨g₂, z⟩, hz⟩⟩, hg⟩ ↦
          have hg' : (S.pullbackLinear f).proj ⟨(g₂, z), hz⟩ = g g₁ :=
            ShortExactExt.mem_pullbackSubmodule.mp hg
          Subtype.ext <| Prod.ext rfl <| Subtype.ext <| Prod.ext
            ((ShortExactExt.pullbackLinear_proj_apply S f _).symm.trans hg').symm rfl
        map_add' := fun x₁ x₂ ↦
          Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (map_add g x₁.1.1 x₂.1.1) rfl)))
        map_smul' := fun r x ↦
          Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (map_smul g r x.1.1) rfl))) }
    comp_inj := LinearMap.ext fun n ↦ Subtype.ext <| by
      let u := (S.pullbackLinear (f.comp g)).inj n
      have hu := ShortExactExt.coe_pullbackLinear_inj S (f.comp g) n
      have hu1 : u.1.1 = 0 := congr_arg Prod.fst hu
      have hu2 : u.1.2 = S.inj n := congr_arg Prod.snd hu
      change (u.1.1, ⟨(g u.1.1, u.1.2), _⟩) =
        (((S.pullbackLinear f).pullbackLinear g).inj n).1
      refine Eq.trans ?_ (ShortExactExt.coe_pullbackLinear_inj (S.pullbackLinear f) g n).symm
      refine Prod.ext hu1 (Subtype.ext ?_)
      refine Eq.trans ?_ (ShortExactExt.coe_pullbackLinear_inj S f n).symm
      exact Prod.ext (by change g u.1.1 = 0; rw [hu1, map_zero]) hu2
    proj_comp := LinearMap.ext fun x ↦ (ShortExactExt.pullbackLinear_proj_apply _ g _).trans
      (ShortExactExt.pullbackLinear_proj_apply S (f.comp g) x).symm }⟩

/-- Left multiplicative action of `G ≃ₗ[R] G` on `ExtClass R N G` via pullback along `α.symm`. -/
noncomputable instance instMulActionLinearEquivExtClass {R N G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup G] [Module R G] :
    MulAction (G ≃ₗ[R] G) (ExtClass R N G) where
  smul α c := ExtClass.pullback α.symm.toLinearMap c
  one_smul c := ExtClass.pullback_id c
  mul_smul α β c := ExtClass.pullback_comp β.symm.toLinearMap α.symm.toLinearMap c

@[simp, grind =]
lemma linearEquiv_smul_extClass {R N G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup G] [Module R G]
    (α : G ≃ₗ[R] G) (c : ExtClass R N G) :
    α • c = ExtClass.pullback α.symm.toLinearMap c := by rfl

/-- Subgroup $\mathrm{Aut}(H, h) \le (H \simeq_R H)$ of middle automorphisms fixing `S.inj`. -/
def AutFixInj {R N H G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup H] [Module R H]
    [AddCommGroup G] [Module R G] (S : ShortExactExt R N H G) : Subgroup (H ≃ₗ[R] H) where
  carrier := {α | α.toLinearMap.comp S.inj = S.inj}
  one_mem' := LinearMap.ext fun _ ↦ rfl
  mul_mem' {α β} hα hβ := LinearMap.ext fun n ↦
    (congr_arg α (LinearMap.congr_fun hβ n)).trans (LinearMap.congr_fun hα n)
  inv_mem' {α} hα := LinearMap.ext fun n ↦
    α.injective (by simpa using (LinearMap.congr_fun hα n).symm)

@[simp, grind =]
lemma mem_autFixInj {R N H G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup H] [Module R H]
    [AddCommGroup G] [Module R G] {S : ShortExactExt R N H G} {α : H ≃ₗ[R] H} :
    α ∈ AutFixInj S ↔ α.toLinearMap.comp S.inj = S.inj := by rfl

/-- Subgroup $\mathrm{Aut}(G, \phi) \le (G \simeq_R G)$ stabilizing `S.extClass`. -/
noncomputable def AutFixExt {R N H G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup H] [Module R H]
    [AddCommGroup G] [Module R G] (S : ShortExactExt R N H G) : Subgroup (G ≃ₗ[R] G) :=
  MulAction.stabilizer (G ≃ₗ[R] G) S.extClass

lemma autFixExt_def {R N H G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup H] [Module R H]
    [AddCommGroup G] [Module R G] (S : ShortExactExt R N H G) :
    AutFixExt S = MulAction.stabilizer (G ≃ₗ[R] G) S.extClass := by rfl

@[simp, grind =]
lemma mem_autFixExt {R N H G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup H] [Module R H]
    [AddCommGroup G] [Module R G] {S : ShortExactExt R N H G} {α : G ≃ₗ[R] G} :
    α ∈ AutFixExt S ↔ α • S.extClass = S.extClass := by rfl

/-- Group isomorphism `AutFixInj S ≃* ShortExactAuto S`. -/
noncomputable def autFixInjMulEquivShortExactAuto {R N H G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup H] [Module R H]
    [AddCommGroup G] [Module R G] (S : ShortExactExt R N H G) :
    AutFixInj S ≃* ShortExactAuto S :=
  (MulEquiv.ofBijective
    ({ toFun := fun a : ShortExactAuto S ↦ ⟨a.midEquiv, mem_autFixInj.mpr a.comp_inj⟩
       map_one' := rfl
       map_mul' := fun _ _ ↦ rfl } : ShortExactAuto S →* AutFixInj S)
    ⟨fun a₁ a₂ h ↦ by
      have hmid : a₁.midEquiv = a₂.midEquiv := congr_arg Subtype.val h
      refine ShortExactAuto.ext hmid (LinearEquiv.ext fun g ↦ ?_)
      obtain ⟨x, rfl⟩ := S.proj_surjective g
      rw [← a₁.proj_midEquiv, hmid, a₂.proj_midEquiv],
     fun ⟨α, hα⟩ ↦ by
      have hα' : α.toLinearMap.comp S.inj = S.inj := mem_autFixInj.mp hα
      have hαinv : α.symm.toLinearMap.comp S.inj = S.inj :=
        mem_autFixInj.mp ((AutFixInj S).inv_mem hα)
      have hker₁ : LinearMap.ker S.proj ≤ LinearMap.ker (S.proj.comp α.toLinearMap) := by
        rw [← S.range_eq_ker]; rintro _ ⟨n, rfl⟩
        have hn : α (S.inj n) = S.inj n := LinearMap.congr_fun hα' n
        change S.proj (α (S.inj n)) = 0; rw [hn, S.proj_inj]
      have hker₂ : LinearMap.ker S.proj ≤ LinearMap.ker (S.proj.comp α.symm.toLinearMap) := by
        rw [← S.range_eq_ker]; rintro _ ⟨n, rfl⟩
        have hn : α.symm (S.inj n) = S.inj n := LinearMap.congr_fun hαinv n
        change S.proj (α.symm (S.inj n)) = 0; rw [hn, S.proj_inj]
      let eQ := S.proj.quotKerEquivOfSurjective S.proj_surjective
      let qFun := ((LinearMap.ker S.proj).liftQ (S.proj.comp α.toLinearMap) hker₁).comp
        eQ.symm.toLinearMap
      let qInv := ((LinearMap.ker S.proj).liftQ (S.proj.comp α.symm.toLinearMap) hker₂).comp
        eQ.symm.toLinearMap
      have hqFun : ∀ x, qFun (S.proj x) = S.proj (α x) := fun x ↦ by
        have hmk : eQ.symm (S.proj x) = Submodule.Quotient.mk x := eQ.injective (by simp [eQ])
        simp [qFun, hmk]
      have hqInv : ∀ x, qInv (S.proj x) = S.proj (α.symm x) := fun x ↦ by
        have hmk : eQ.symm (S.proj x) = Submodule.Quotient.mk x := eQ.injective (by simp [eQ])
        simp [qInv, hmk]
      let β : G ≃ₗ[R] G := LinearEquiv.ofLinearMap qFun qInv
        (LinearMap.ext fun g ↦ by obtain ⟨x, rfl⟩ := S.proj_surjective g; simp [hqInv, hqFun])
        (LinearMap.ext fun g ↦ by obtain ⟨x, rfl⟩ := S.proj_surjective g; simp [hqFun, hqInv])
      exact ⟨⟨α, β, hα', LinearMap.ext fun x ↦ (hqFun x).symm⟩, rfl⟩⟩).symm

@[simp, grind =]
lemma autFixInjMulEquivShortExactAuto_apply_midEquiv {R N H G : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup H] [Module R H]
    [AddCommGroup G] [Module R G] (S : ShortExactExt R N H G) (α : AutFixInj S) :
    (autFixInjMulEquivShortExactAuto S α).midEquiv = α.1 :=
  congr_arg Subtype.val ((autFixInjMulEquivShortExactAuto S).symm_apply_apply α)

/-- Group isomorphism `ShortExactAuto S ≃* AutFixExt S` for $0 \to \mathbb{Z}_p^k \to H \to G \to 0$
when $G$ is an additive $p$-group. -/
noncomputable def shortExactAutoMulEquivAutFixExt {p k : ℕ} [Fact p.Prime] {H G : Type*}
    [AddCommGroup H] [Module ℤ_[p] H] [AddCommGroup G] [Module ℤ_[p] G]
    (hG : IsAddPGroup p G) (S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) H G) :
    ShortExactAuto S ≃* AutFixExt S :=
  MulEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨a.quotEquiv, by
        rw [mem_autFixExt, linearEquiv_smul_extClass, ExtClass.pullback_extClass, extClass_eq_iff]
        exact ⟨{
          equiv :=
            { toFun := fun p ↦ a.midEquiv p.1.2
              invFun := fun x ↦ ⟨(S.proj x, a.midEquiv.symm x),
                ShortExactExt.mem_pullbackSubmodule.mpr ((a⁻¹ : ShortExactAuto S).proj_midEquiv x)⟩
              left_inv := fun ⟨⟨g, y⟩, hy⟩ ↦ Subtype.ext <| Prod.ext
                ((a.proj_midEquiv y).trans
                  ((congr_arg a.quotEquiv (ShortExactExt.mem_pullbackSubmodule.mp hy)).trans
                    (a.quotEquiv.apply_symm_apply g)))
                (a.midEquiv.symm_apply_apply y)
              right_inv := fun x ↦ a.midEquiv.apply_symm_apply x
              map_add' := fun p₁ p₂ ↦ map_add a.midEquiv p₁.1.2 p₂.1.2
              map_smul' := fun c p ↦ map_smul a.midEquiv c p.1.2 }
          comp_inj := LinearMap.ext fun n ↦ by
            change a.midEquiv (((S.pullbackLinear a.quotEquiv.symm.toLinearMap).inj n).1.2) = _
            rw [ShortExactExt.coe_pullbackLinear_inj]; exact a.midEquiv_inj n
          proj_comp := LinearMap.ext fun p ↦
            (a.proj_midEquiv p.1.2).trans
              ((congr_arg a.quotEquiv (ShortExactExt.mem_pullbackSubmodule.mp p.2)).trans
                ((a.quotEquiv.apply_symm_apply p.1.1).trans
                  (ShortExactExt.pullbackLinear_proj_apply S _ p).symm)) }⟩⟩
       map_one' := rfl
       map_mul' := fun _ _ ↦ rfl } : ShortExactAuto S →* AutFixExt S)
    ⟨(injective_iff_map_eq_one _).mpr fun a ha ↦ by
      have hquot : a.quotEquiv = 1 := congr_arg Subtype.val ha
      refine ShortExactAuto.ext (LinearEquiv.ext fun x ↦ ?_) hquot
      change a.midEquiv x = x
      have hproj_sub : S.proj (a.midEquiv x - x) = 0 := by
        rw [map_sub, a.proj_midEquiv, hquot]; exact sub_self (S.proj x)
      obtain ⟨n, hn⟩ := S.exists_inj_of_proj_eq_zero hproj_sub
      obtain ⟨m, hm⟩ := hG (S.proj x)
      obtain ⟨v, hv⟩ := S.exists_inj_of_proj_eq_zero (by rw [map_nsmul, hm])
      have hpm_n : (p ^ m) • n = 0 := S.inj_injective <| by
        rw [map_nsmul, hn, smul_sub, ← map_nsmul, ← hv, a.midEquiv_inj, sub_self, map_zero]
      have hn0 : n = 0 := by
        have hpz : (p : ℤ_[p]) ^ m ≠ 0 :=
          pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        refine funext fun i ↦ ?_
        have hi := congr_fun hpm_n i
        rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_pow] at hi
        exact (mul_eq_zero.mp hi).resolve_left hpz
      rw [hn0, S.inj.map_zero] at hn
      exact sub_eq_zero.mp hn.symm,
     fun ⟨β, hβ⟩ ↦ by
      rw [mem_autFixExt, linearEquiv_smul_extClass, ExtClass.pullback_extClass,
        extClass_eq_iff] at hβ
      obtain ⟨e⟩ := hβ
      let qβ : H ≃ₗ[ℤ_[p]] ↥(S.pullbackSubmodule β.symm.toLinearMap) :=
        { toFun := fun y ↦ ⟨(β (S.proj y), y),
            ShortExactExt.mem_pullbackSubmodule.mpr (β.symm_apply_apply _).symm⟩
          invFun := fun p ↦ p.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨g, y⟩, hy⟩ ↦ Subtype.ext <| Prod.ext
            ((congr_arg β (ShortExactExt.mem_pullbackSubmodule.mp hy)).trans
              (β.apply_symm_apply g)) rfl
          map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext (by simp) rfl
          map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (by simp) rfl }
      exact ⟨{
        midEquiv := qβ.trans e.equiv
        quotEquiv := β
        comp_inj := LinearMap.ext fun n ↦ by
          have hq : qβ (S.inj n) = (S.pullbackLinear β.symm.toLinearMap).inj n := Subtype.ext <| by
            rw [ShortExactExt.coe_pullbackLinear_inj]
            exact Prod.ext (by change β (S.proj (S.inj n)) = 0; rw [S.proj_inj, map_zero]) rfl
          change e.equiv (qβ (S.inj n)) = S.inj n
          rw [hq, e.equiv_inj]
        proj_comp := LinearMap.ext fun y ↦
          (e.proj_equiv (qβ y)).trans (ShortExactExt.pullbackLinear_proj_apply S _ (qβ y)) }, rfl⟩⟩

@[simp, grind =]
lemma shortExactAutoMulEquivAutFixExt_apply_coe {p k : ℕ} [Fact p.Prime] {H G : Type*}
    [AddCommGroup H] [Module ℤ_[p] H] [AddCommGroup G] [Module ℤ_[p] G]
    (hG : IsAddPGroup p G) (S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) H G)
    (a : ShortExactAuto S) :
    (shortExactAutoMulEquivAutFixExt hG S a : G ≃ₗ[ℤ_[p]] G) = a.quotEquiv := by rfl

/-- Stabilizer group isomorphism $\mathrm{Aut}(H, h) \simeq \mathrm{Aut}(G, \phi)$. -/
noncomputable def autFixInjMulEquivAutFixExt {p k : ℕ} [Fact p.Prime] {H G : Type*}
    [AddCommGroup H] [Module ℤ_[p] H] [AddCommGroup G] [Module ℤ_[p] G]
    (hG : IsAddPGroup p G) (S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) H G) :
    AutFixInj S ≃* AutFixExt S :=
  (autFixInjMulEquivShortExactAuto S).trans (shortExactAutoMulEquivAutFixExt hG S)

/-- Equality of stabilizer cardinalities $|\mathrm{Aut}(H, h)| = |\mathrm{Aut}(G, \phi)|$. -/
theorem natCard_autFixInj_eq_natCard_autFixExt {p k : ℕ} [Fact p.Prime] {H G : Type*}
    [AddCommGroup H] [Module ℤ_[p] H] [AddCommGroup G] [Module ℤ_[p] G]
    (hG : IsAddPGroup p G) (S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) H G) :
    Nat.card (AutFixInj S) = Nat.card (AutFixExt S) :=
  Nat.card_congr (autFixInjMulEquivAutFixExt hG S).toEquiv

end Stabilizers

/-! ### 4. Random Transition Probability Kernels -/

section TransitionKernels

private lemma hasSum_card_fiber_div {α β : Type*} [Finite α] (hα : Nat.card α ≠ 0) (f : α → β) :
    HasSum (fun b : β ↦ (Nat.card {a : α // f a = b} : ℝ) / (Nat.card α : ℝ)) 1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S : Finset β := Finset.univ.image f
  have hzero : ∀ b ∉ S, (Nat.card {a : α // f a = b} : ℝ) / (Nat.card α : ℝ) = 0 := fun b hb ↦ by
    have : IsEmpty {a : α // f a = b} :=
      ⟨fun ⟨a, ha⟩ ↦ hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)⟩
    simp
  have hsum : (∑ b ∈ S, (Nat.card {a : α // f a = b} : ℝ) / (Nat.card α : ℝ)) = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hcard : ∀ b : β, Nat.card {a : α // f a = b} = (Finset.univ.filter (f · = b)).card :=
      fun b ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [hcard]; norm_cast
    have htot : (∑ b ∈ S, (Finset.univ.filter (f · = b)).card) = Nat.card α := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact (Finset.card_eq_sum_card_image f Finset.univ).symm
    rw [htot, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hα)]
  exact hsum ▸ hasSum_sum_of_ne_finset_zero hzero

/-- Transition probability kernel $d^{*k}(G, H) = \mathbb{P}(G \xrightarrow{d^{*k}} H)$ from
`X0 p` to `Xk p k`. -/
noncomputable def probDkStar (p k : ℕ) [Fact p.Prime] (G : X0 p) (H : Xk p k) : ℝ :=
  (Nat.card {c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) // midClassK p k G c = H} : ℝ) /
    ((Nat.card (Group0 G) : ℝ) ^ k)

lemma probDkStar_def (p k : ℕ) [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    probDkStar p k G H =
      (Nat.card {c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) // midClassK p k G c = H} : ℝ) /
        ((Nat.card (Group0 G) : ℝ) ^ k) := by rfl

/-- Rank-$1$ transition kernel $d^*(G, H) = d^{*1}(G, H)$ from `X0 p` to `Xk p 1`. -/
noncomputable def probDStar (p : ℕ) [Fact p.Prime] : X0 p → Xk p 1 → ℝ := probDkStar p 1

lemma probDStar_def (p : ℕ) [Fact p.Prime] : probDStar p = probDkStar p 1 := by rfl

@[simp, grind =]
lemma probDStar_apply (p : ℕ) [Fact p.Prime] (G : X0 p) (H : Xk p 1) :
    probDStar p G H = probDkStar p 1 G H := by rfl

/-- Nonnegativity of `probDkStar`. -/
theorem probDkStar_nonneg {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    0 ≤ probDkStar p k G H :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- Upper bound `probDkStar p k G H ≤ 1`. -/
theorem probDkStar_le_one {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    probDkStar p k G H ≤ 1 := by
  rw [probDkStar_def]
  have hp : p.Prime := Fact.out
  have hpos : 0 < (Nat.card (Group0 G) : ℝ) ^ k := by
    rw [natCard_group0 hp G, Nat.cast_pow]
    exact pow_pos (pow_pos (Nat.cast_pos.mpr hp.pos) _) k
  rw [div_le_one hpos, ← Nat.cast_pow, ← natCard_extClass_padic_pi G]
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- Row-sum normalization $\sum_{H \in X_k} d^{*k}(G, H) = 1$. -/
theorem hasSum_probDkStar_one {p k : ℕ} [Fact p.Prime] (G : X0 p) :
    HasSum (probDkStar p k G) 1 := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) ≠ 0 := by
    rw [natCard_extClass_padic_pi G, natCard_group0 hp G]
    exact pow_ne_zero k (pow_ne_zero _ hp.ne_zero)
  refine (hasSum_card_fiber_div hcard (midClassK p k G)).congr_fun fun H ↦ ?_
  rw [probDkStar_def, natCard_extClass_padic_pi G, Nat.cast_pow]

/-- $\mathbb{Z}_p$-submodule of $M$ spanned by `h : Fin k → M`. -/
noncomputable def cokerPiSubmodule (p k : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (h : Fin k → M) : Submodule ℤ_[p] M :=
  Submodule.span ℤ_[p] (Set.range h)

lemma cokerPiSubmodule_def (p k : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (h : Fin k → M) :
    cokerPiSubmodule p k h = Submodule.span ℤ_[p] (Set.range h) := by rfl

/-- Canonical $\mathbb{Z}_p$-linear equivalence
$\mathrm{Hom}_{\mathbb{Z}_p}(\mathbb{Z}_p^k, M) \simeq_{\mathbb{Z}_p} M^k$. -/
noncomputable def homPadicPiLinearEquiv (p k : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p] M] : ((Fin k → ℤ_[p]) →ₗ[ℤ_[p]] M) ≃ₗ[ℤ_[p]] (Fin k → M) where
  toFun f i := f (Pi.single i 1)
  invFun h :=
    { toFun := fun v ↦ ∑ i : Fin k, v i • h i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  left_inv f := LinearMap.ext fun v ↦ by
    change (∑ i : Fin k, v i • f (Pi.single i 1)) = f v
    have hv : (∑ i : Fin k, v i • (Pi.single (M := fun _ ↦ ℤ_[p]) i 1)) = v := funext fun j ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    simp_rw [← map_smul, ← map_sum, hv]
  right_inv h := funext fun i ↦ by
    change (∑ j : Fin k, (Pi.single (M := fun _ ↦ ℤ_[p]) i 1 j) • h j) = h i
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, zero_smul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma homPadicPiLinearEquiv_apply (p k : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p] M] (f : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] M) (i : Fin k) :
    homPadicPiLinearEquiv p k M f i = f (Pi.single i 1) := by rfl

@[simp, grind =]
lemma homPadicPiLinearEquiv_symm_apply (p k : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p] M] (h : Fin k → M) (v : Fin k → ℤ_[p]) :
    (homPadicPiLinearEquiv p k M).symm h v = ∑ i : Fin k, v i • h i := by rfl

/-- The range of $f : \mathbb{Z}_p^k \to_{\mathbb{Z}_p} M$ equals
`cokerPiSubmodule p k (homPadicPiLinearEquiv p k M f)`. -/
theorem range_eq_cokerPiSubmodule (p k : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (f : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] M) :
    LinearMap.range f = cokerPiSubmodule p k (homPadicPiLinearEquiv p k M f) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨Pi.single i 1, rfl⟩)
  rintro _ ⟨v, rfl⟩
  have hf := ((homPadicPiLinearEquiv p k M).symm_apply_apply f).symm
  rw [congr_arg (fun g ↦ g v) hf, homPadicPiLinearEquiv_symm_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp, grind =]
lemma range_homPadicPiLinearEquiv_symm (p k : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (h : Fin k → M) :
    LinearMap.range ((homPadicPiLinearEquiv p k M).symm h) = cokerPiSubmodule p k h := by
  rw [range_eq_cokerPiSubmodule, LinearEquiv.apply_symm_apply]

private lemma isAddPGroup_of_finite_padicModule {p : ℕ} [Fact p.Prime] (Q : Type*)
    [AddCommGroup Q] [Module ℤ_[p] Q] [Finite Q] : IsAddPGroup p Q := fun q ↦ by
  have hn0 : addOrderOf q ≠ 0 := (isOfFinAddOrder_of_finite q).addOrderOf_pos.ne'
  obtain ⟨m, u, hu, hnu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p (Fact.out : p.Prime).ne_one
  have hnsmul : (u : ℤ_[p]) • ((p ^ m) • q) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← mul_nsmul, ← hnu, addOrderOf_nsmul_eq_zero]
  obtain ⟨v, hv⟩ := (PadicInt.isUnit_natCast_iff (p := p) (n := u)).mpr hu
  have hv1 : ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) = 1 := by rw [← hv]; exact Units.inv_mul v
  refine ⟨m, ?_⟩
  rw [← one_smul ℤ_[p] ((p ^ m) • q), ← hv1, mul_smul, hnsmul, smul_zero]

/-- Whenever `GroupK H ⧸ cokerPiSubmodule p k h` is finite, `(homPadicPiLinearEquiv ...).symm h`
is injective and `GroupK H ⧸ cokerPiSubmodule p k h` is an additive $p$-group. -/
theorem injective_of_finite_quotient_cokerPiSubmodule {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    Injective ((homPadicPiLinearEquiv p k (GroupK H)).symm h) ∧
      IsAddPGroup p (GroupK H ⧸ cokerPiSubmodule p k h) := by
  let Q := GroupK H ⧸ cokerPiSubmodule p k h
  have hQ : IsAddPGroup p Q := isAddPGroup_of_finite_padicModule Q
  refine ⟨?_, hQ⟩
  obtain ⟨r, hprQ⟩ := exists_pow_nsmul_eq_zero_of_finite hQ
  let f := (homPadicPiLinearEquiv p k (GroupK H)).symm h
  let g : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
    (LinearMap.snd ℤ_[p] (Group0 H.tors) (Fin k → ℤ_[p])).comp f
  obtain ⟨eL⟩ := nonempty_linearEquiv_pi_of_pow_smul_mem r (LinearMap.range g) fun v ↦ by
    have hmk : Submodule.Quotient.mk (p := cokerPiSubmodule p k h)
        ((p ^ r) • ((0, v) : GroupK H)) = 0 := by rw [Submodule.Quotient.mk_smul, hprQ]
    rw [Submodule.Quotient.mk_eq_zero, ← range_homPadicPiLinearEquiv_symm] at hmk
    obtain ⟨u, hu⟩ := hmk
    refine ⟨u, ?_⟩
    change (f u).2 = ((p : ℤ_[p]) ^ r) • v
    rw [hu, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; rfl
  let g' : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) := eL.toLinearMap.comp g.rangeRestrict
  have hg'_surj : Surjective g' := eL.surjective.comp g.surjective_rangeRestrict
  let bStd := Pi.basisFun ℤ_[p] (Fin k)
  let sec : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
    bStd.constr ℤ_[p] fun i ↦ (hg'_surj (bStd i)).choose
  have hcomp_right : g'.comp sec = LinearMap.id := bStd.ext fun i ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change g' (bStd.constr ℤ_[p] (fun j ↦ (hg'_surj (bStd j)).choose) (bStd i)) = bStd i
    rw [Module.Basis.constr_basis]
    exact (hg'_surj (bStd i)).choose_spec
  have hmat_left : LinearMap.toMatrix bStd bStd sec * LinearMap.toMatrix bStd bStd g' = 1 :=
    mul_eq_one_comm.mp
      (by rw [← LinearMap.toMatrix_comp bStd bStd bStd, hcomp_right, LinearMap.toMatrix_id])
  have hcomp_left : sec.comp g' = LinearMap.id := (LinearMap.toMatrix bStd bStd).injective
    (by rw [LinearMap.toMatrix_comp bStd bStd bStd, hmat_left, LinearMap.toMatrix_id])
  have hg'_inj : Injective g' :=
    LeftInverse.injective (g := sec) fun v ↦ LinearMap.congr_fun hcomp_left v
  exact fun u v huv ↦ hg'_inj <| congr_arg eL <| Subtype.ext <| congr_arg Prod.snd huv

/-- Canonical short exact sequence
$0 \to \mathbb{Z}_p^k \to \mathrm{GroupK}\,H \to \mathrm{GroupK}\,H / \mathrm{im}(h) \to 0$
when the cokernel is finite. -/
noncomputable def cokerPiShortExact {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) (GroupK H) (GroupK H ⧸ cokerPiSubmodule p k h) where
  inj := (homPadicPiLinearEquiv p k (GroupK H)).symm h
  proj := (cokerPiSubmodule p k h).mkQ
  inj_injective := (injective_of_finite_quotient_cokerPiSubmodule H h hFin).1
  proj_surjective := Submodule.mkQ_surjective _
  range_eq_ker := by rw [range_homPadicPiLinearEquiv_symm, Submodule.ker_mkQ]

@[simp]
lemma cokerPiShortExact_inj {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    (cokerPiShortExact H h hFin).inj = (homPadicPiLinearEquiv p k (GroupK H)).symm h := by
  rfl

@[simp]
lemma cokerPiShortExact_proj {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    (cokerPiShortExact H h hFin).proj = (cokerPiSubmodule p k h).mkQ := by
  rfl

/-- Transition probability kernel $d^k(H, G) = \mathbb{P}(H \xrightarrow{d^k} G)$ from `Xk p k`
to `X0 p`. -/
noncomputable def probDk (p k : ℕ) [Fact p.Prime] (H : Xk p k) (G : X0 p) : ℝ :=
  (haarProb (Fin k → GroupK H)).real
    {h : Fin k → GroupK H | Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)}

lemma probDk_def (p k : ℕ) [Fact p.Prime] (H : Xk p k) (G : X0 p) :
    probDk p k H G =
      (haarProb (Fin k → GroupK H)).real
        {h : Fin k → GroupK H | Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)} := by
  rfl

/-- Rank-$1$ transition kernel $d(H, G) = d^1(H, G)$ from `Xk p 1` to `X0 p`. -/
noncomputable def probD (p : ℕ) [Fact p.Prime] : Xk p 1 → X0 p → ℝ := probDk p 1

lemma probD_def (p : ℕ) [Fact p.Prime] : probD p = probDk p 1 := by rfl

@[simp, grind =]
lemma probD_apply (p : ℕ) [Fact p.Prime] (H : Xk p 1) (G : X0 p) :
    probD p H G = probDk p 1 H G := by rfl

/-- At rank $1$, `probD p H G` agrees with the `haarProb (GroupK H)` measure of cyclic quotients
isomorphic to `Group0 G`. -/
theorem probD_eq_haarProb_groupK {p : ℕ} [Fact p.Prime] (H : Xk p 1) (G : X0 p) :
    probD p H G =
      (haarProb (GroupK H)).real
        {x : GroupK H |
          Nonempty ((GroupK H ⧸ Submodule.span ℤ_[p] ({x} : Set (GroupK H))) ≃+ Group0 G)} := by
  let eAdd : (Fin 1 → GroupK H) ≃+ GroupK H :=
    { toFun := fun h ↦ h 0, invFun := fun x _ ↦ x,
      left_inv := fun h ↦ funext fun i ↦ by fin_cases i; rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eHomeo : (Fin 1 → GroupK H) ≃ₜ GroupK H := Homeomorph.funUnique (Fin 1) (GroupK H)
  have hmap : (haarProb (Fin 1 → GroupK H)).map eHomeo.toMeasurableEquiv = haarProb (GroupK H) :=
    haarProb_map_addEquiv eAdd (continuous_apply 0)
  rw [probD_apply, probDk_def, ← hmap, Measure.real_def, Measure.real_def,
    MeasurableEquiv.map_apply]
  have hset : (eHomeo.toMeasurableEquiv ⁻¹'
      {x : GroupK H |
        Nonempty ((GroupK H ⧸ Submodule.span ℤ_[p] ({x} : Set (GroupK H))) ≃+ Group0 G)}) =
      {h : Fin 1 → GroupK H | Nonempty ((GroupK H ⧸ cokerPiSubmodule p 1 h) ≃+ Group0 G)} := by
    ext h
    have hrng : Set.range h = ({h 0} : Set (GroupK H)) := Set.ext fun _ ↦
      ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun hy ↦ ⟨0, hy.symm⟩⟩
    change Nonempty ((GroupK H ⧸ Submodule.span ℤ_[p] ({h 0} : Set (GroupK H))) ≃+ Group0 G) ↔
      Nonempty ((GroupK H ⧸ Submodule.span ℤ_[p] (Set.range h)) ≃+ Group0 G)
    rw [hrng]
  rw [hset]

/-- Nonnegativity of `probDk`. -/
theorem probDk_nonneg {p k : ℕ} [Fact p.Prime] (H : Xk p k) (G : X0 p) : 0 ≤ probDk p k H G := by
  rw [probDk_def, Measure.real_def]; exact ENNReal.toReal_nonneg

/-- At $k = 0$, `probDk p 0 H G` is the Kronecker delta $\mathbf{1}_{H_{\mathrm{tors}} = G}$. -/
@[simp, grind =]
theorem probDk_zero_apply {p : ℕ} [Fact p.Prime] (H : Xk p 0) (G : X0 p) :
    probDk p 0 H G = if H.tors = G then 1 else 0 := by
  rw [probDk_def]
  have heqv : ∀ h : Fin 0 → GroupK H,
      Nonempty ((GroupK H ⧸ cokerPiSubmodule p 0 h) ≃+ Group0 G) ↔ H.tors = G := fun h ↦ by
    have hbot : cokerPiSubmodule p 0 h = ⊥ := by simp [cokerPiSubmodule, Set.range_eq_empty]
    let eQuot : (GroupK H ⧸ cokerPiSubmodule p 0 h) ≃+ Group0 H.tors :=
      ((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)).toAddEquiv.trans
        { toFun := Prod.fst, invFun := fun g ↦ (g, Fin.elim0),
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i),
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact ⟨fun ⟨e⟩ ↦ (isFiniteAbelianPGroupReps_group0 Fact.out).injective ⟨eQuot.symm.trans e⟩,
      fun hEq ↦ hEq ▸ ⟨eQuot⟩⟩
  split_ifs with hHG
  · have hset : {h : Fin 0 → GroupK H |
        Nonempty ((GroupK H ⧸ cokerPiSubmodule p 0 h) ≃+ Group0 G)} = Set.univ :=
      Set.eq_univ_of_forall fun h ↦ (heqv h).mpr hHG
    rw [hset]; simp [Measure.real_def]
  · have hset : {h : Fin 0 → GroupK H |
        Nonempty ((GroupK H ⧸ cokerPiSubmodule p 0 h) ≃+ Group0 G)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh ↦ hHG ((heqv h).mp hh)
    rw [hset]; simp [Measure.real_def]

/-- Composite Markov transition kernel $\Delta_0^{\mathbb{Z}_p^k}$ on `X0 p`. -/
noncomputable def probDelta0K (p k : ℕ) [Fact p.Prime] (G G' : X0 p) : ℝ :=
  ∑' H : Xk p k, probDkStar p k G H * probDk p k H G'

lemma probDelta0K_def (p k : ℕ) [Fact p.Prime] (G G' : X0 p) :
    probDelta0K p k G G' = ∑' H : Xk p k, probDkStar p k G H * probDk p k H G' := by rfl

/-- Cohen–Lenstra random walk kernel $\Delta_0 = d \circ d^*$ on `X0 p`. -/
noncomputable def probDelta0 (p : ℕ) [Fact p.Prime] : X0 p → X0 p → ℝ := probDelta0K p 1

lemma probDelta0_def (p : ℕ) [Fact p.Prime] : probDelta0 p = probDelta0K p 1 := by rfl

@[simp, grind =]
lemma probDelta0_apply (p : ℕ) [Fact p.Prime] (G G' : X0 p) :
    probDelta0 p G G' = probDelta0K p 1 G G' := by rfl

/-- Nonnegativity of `probDelta0K`. -/
theorem probDelta0K_nonneg {p k : ℕ} [Fact p.Prime] (G G' : X0 p) : 0 ≤ probDelta0K p k G G' :=
  tsum_nonneg fun H ↦ mul_nonneg (probDkStar_nonneg G H) (probDk_nonneg H G')

/-- Auxiliary kernel $\delta_0(G, B)$ giving the probability that a uniformly random character
$\chi \in \mathrm{Hom}(\mathrm{Group0}\,G, \mathbb{Q}_p / \mathbb{Z}_p)$ has kernel isomorphic to
`Group0 B`. -/
noncomputable def probSmallDelta0 (p : ℕ) [Fact p.Prime] (G B : X0 p) : ℝ :=
  (Nat.card {χ : Group0 G →+ QpModZp p // Nonempty (↥χ.ker ≃+ Group0 B)} : ℝ) /
    (Nat.card (Group0 G) : ℝ)

lemma probSmallDelta0_def (p : ℕ) [Fact p.Prime] (G B : X0 p) :
    probSmallDelta0 p G B =
      (Nat.card {χ : Group0 G →+ QpModZp p // Nonempty (↥χ.ker ≃+ Group0 B)} : ℝ) /
        (Nat.card (Group0 G) : ℝ) := by rfl

/-- Nonnegativity of `probSmallDelta0`. -/
theorem probSmallDelta0_nonneg {p : ℕ} [Fact p.Prime] (G B : X0 p) : 0 ≤ probSmallDelta0 p G B :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Row-sum normalization $\sum_{B \in X_0} \delta_0(G, B) = 1$. -/
theorem hasSum_probSmallDelta0_one {p : ℕ} [Fact p.Prime] (G : X0 p) :
    HasSum (probSmallDelta0 p G) 1 := by
  have hp : p.Prime := Fact.out
  have : Finite (Group0 G →+ QpModZp p) := Finite.of_equiv _ (group0SelfPairing G).toEquiv
  have hcard : Nat.card (Group0 G →+ QpModZp p) ≠ 0 := by
    rw [natCard_addMonoidHom_qpModZp (Group0 G) (isAddPGroup_group0 G), natCard_group0 hp G]
    exact pow_ne_zero _ hp.ne_zero
  let kerClass : (Group0 G →+ QpModZp p) → X0 p :=
    fun χ ↦ classOf0 p ↥χ.ker (isAddPGroup_addSubgroup (isAddPGroup_group0 G) χ.ker)
  refine (hasSum_card_fiber_div hcard kerClass).congr_fun fun B ↦ ?_
  rw [probSmallDelta0_def, natCard_addMonoidHom_qpModZp (Group0 G) (isAddPGroup_group0 G)]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun χ ↦ ?_)
  change Nonempty (↥χ.ker ≃+ Group0 B) ↔ classOf0 p ↥χ.ker _ = B
  rw [← classOf0_group0 B (isAddPGroup_group0 B), classOf0_eq_iff,
    classOf0_group0 B (isAddPGroup_group0 B)]

/-- Character-kernel reformulation of $d^{*k}(G, B \times \mathbb{Z}_p^k)$. -/
theorem probDkStar_eq_card_ker_div {p k : ℕ} [Fact p.Prime] (G B : X0 p) :
    probDkStar p k G ⟨B⟩ =
      (Nat.card {φ : Group0 G →ₗ[ℤ_[p]] (Fin k → QpModZp p) //
        Nonempty (↥(LinearMap.ker φ) ≃+ Group0 B)} : ℝ) /
        ((Nat.card (Group0 G) : ℝ) ^ k) := by
  rw [probDkStar_def]; congr 2
  refine Nat.card_congr (Equiv.subtypeEquiv (charToExtEquiv p k G).symm fun c ↦ ?_)
  let φ := (charToExtEquiv p k G).symm c
  have hc : c = charToExtEquiv p k G φ := (Equiv.apply_symm_apply _ c).symm
  let hK : IsAddPGroup p ↥(LinearMap.ker φ) :=
    fun x ↦ let ⟨m, hm⟩ := isAddPGroup_group0 G x.1; ⟨m, Subtype.ext hm⟩
  change midClassK p k G c = ⟨B⟩ ↔ Nonempty (↥(LinearMap.ker φ) ≃+ Group0 B)
  rw [hc, Xk.ext_iff, midClassK_charToExtEquiv_tors G φ hK]
  dsimp only
  rw [← classOf0_eq_iff p ↥(LinearMap.ker φ) hK (Group0 B) (isAddPGroup_group0 B),
    classOf0_group0 B (isAddPGroup_group0 B)]

/-- Equality $d^*(B, F \times \mathbb{Z}_p) = \delta_0(B, F)$. -/
theorem probDStar_eq_probSmallDelta0 {p : ℕ} [Fact p.Prime] (B F : X0 p) :
    probDStar p B ⟨F⟩ = probSmallDelta0 p B F := by
  rw [probDStar_apply, probDkStar_eq_card_ker_div, pow_one, probSmallDelta0_def]; congr 2
  let eQ := LinearEquiv.funUnique (Fin 1) ℤ_[p] (QpModZp p)
  let eHom : (Group0 B →ₗ[ℤ_[p]] (Fin 1 → QpModZp p)) ≃ (Group0 B →+ QpModZp p) :=
    { toFun := fun φ ↦ (eQ.toLinearMap.comp φ).toAddMonoidHom
      invFun := fun χ ↦
        eQ.symm.toLinearMap.comp ((padicLinearEquivAddMonoidHom (isAddPGroup_group0 B)).symm χ)
      left_inv := fun φ ↦ LinearMap.ext fun g ↦ funext fun i ↦ by fin_cases i; simp [eQ]
      right_inv := fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp [eQ] }
  refine Nat.card_congr (Equiv.subtypeEquiv eHom fun φ ↦ ?_)
  have hmem : ∀ x : Group0 B, x ∈ LinearMap.ker φ ↔ x ∈ (eHom φ).ker := fun x ↦ by
    change φ x = 0 ↔ φ x 0 = 0
    exact ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  let eSub : ↥(LinearMap.ker φ) ≃+ ↥(eHom φ).ker :=
    { toFun := fun z ↦ ⟨z.1, (hmem z.1).mp z.2⟩
      invFun := fun z ↦ ⟨z.1, (hmem z.1).mpr z.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact ⟨fun ⟨e⟩ ↦ ⟨eSub.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eSub.trans e⟩⟩

/-- Dual cyclic-quotient characterization of $\delta_0(G, B)$. -/
theorem probSmallDelta0_eq_card_quot_div {p : ℕ} [Fact p.Prime] (G B : X0 p) :
    probSmallDelta0 p G B =
      (Nat.card {y : Group0 G //
        Nonempty ((Group0 G ⧸ AddSubgroup.zmultiples y) ≃+ Group0 B)} : ℝ) /
        (Nat.card (Group0 G) : ℝ) := by
  rw [probSmallDelta0_def]; congr 2
  refine Nat.card_congr (Equiv.subtypeEquiv (group0SelfPairing G).symm.toEquiv fun χ ↦ ?_)
  let y := (group0SelfPairing G).symm χ
  have hy : group0SelfPairing G y = χ := (group0SelfPairing G).apply_symm_apply χ
  have hIso : Nonempty (↥χ.ker ≃+ (Group0 G ⧸ AddSubgroup.zmultiples y)) := by
    rw [← hy]; exact nonempty_ker_selfPairing_addEquiv_quot G y
  obtain ⟨eQ⟩ := hIso
  exact ⟨fun ⟨e⟩ ↦ ⟨eQ.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eQ.trans e⟩⟩

/-- Upper-triangularity of $\delta_0$ on `X0 p`: if $\neg (B \le G)$, then $\delta_0(G, B) = 0$. -/
theorem probSmallDelta0_eq_zero_of_not_le {p : ℕ} [Fact p.Prime] {G B : X0 p}
    (h : ¬ B ≤ G) : probSmallDelta0 p G B = 0 := by
  rw [probSmallDelta0_def]
  have : IsEmpty {χ : Group0 G →+ QpModZp p // Nonempty (↥χ.ker ≃+ Group0 B)} := ⟨fun ⟨χ, ⟨e⟩⟩ ↦ by
    let hK := isAddPGroup_addSubgroup (isAddPGroup_group0 G) χ.ker
    have hEq : classOf0 p ↥χ.ker hK = B := by
      rw [← classOf0_group0 B (isAddPGroup_group0 B), classOf0_eq_iff]
      exact ⟨e⟩
    exact h (hEq ▸ classOf0_ker_le G χ hK)⟩
  simp

/-- Diagonal entry of $\delta_0$: $\delta_0(F, F) = |\mathrm{Group0}\,F|^{-1}$. -/
theorem probSmallDelta0_self {p : ℕ} [Fact p.Prime] (F : X0 p) :
    probSmallDelta0 p F F = (Nat.card (Group0 F) : ℝ)⁻¹ := by
  rw [probSmallDelta0_def]
  have : Unique {χ : Group0 F →+ QpModZp p // Nonempty (↥χ.ker ≃+ Group0 F)} :=
    { default := ⟨0, ⟨by rw [AddMonoidHom.ker_zero]; exact AddSubgroup.topEquiv⟩⟩
      uniq := fun ⟨χ, ⟨e⟩⟩ ↦ Subtype.ext <| AddMonoidHom.ext fun x ↦ by
        have htop : χ.ker = ⊤ := AddSubgroup.eq_top_of_card_eq χ.ker (Nat.card_congr e.toEquiv)
        exact AddMonoidHom.mem_ker.mp (htop.symm ▸ AddSubgroup.mem_top x) }
  rw [Nat.card_unique, Nat.cast_one, one_div]

end TransitionKernels

end Papers.arxiv_2408_06492

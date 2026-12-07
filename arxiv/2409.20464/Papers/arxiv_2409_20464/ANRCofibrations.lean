module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Gavrilovich, "Finite combinatorics
   implicit in the basic definitions of topology", arXiv:2409.20464,
   https://arxiv.org/abs/2409.20464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20464.Defs
public import Papers.arxiv_2409_20464.NormalityFibrations
public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Topology.Homotopy.Extension.NDRPair
public import TauCeti.Topology.Homotopy.HurewiczFibration.RelativeLifting
import TauCeti.Topology.Homotopy.OpenBoxLifting
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UrysohnsLemma

/-!
# ANR Cofibrations and Trivial Hurewicz Fibrations

This module formalizes the ANR cofibration and trivial Hurewicz fibration corollaries of
Section 3.2.3 of arXiv:2409.20464, proved under standard Lean axioms:

* `isClosedHurewiczCofibration_of_anr`: every closed embedding between metrizable ANRs is a closed
  Hurewicz cofibration (via Borsuk's closed gluing theorem and the cylinder retraction criterion).
* `coro_ANR_C`: for metrizable ANRs `A, X` and `f : A ⟶ X`, being a closed embedding, being a
  closed Hurewicz cofibration, and belonging to `{M → Λ}^l` are equivalent.
* `hasLiftingProperty_of_isClosedHurewiczCofibration_of_isTrivialHurewiczFibration`: Strøm's
  lifting theorem — every closed Hurewicz cofibration has the left lifting property with respect to
  every trivial Hurewicz fibration.
* `isTrivialSerreFibration_of_mem_lr_ANR` and `mem_lr_ANR_of_isTrivialHurewiczFibration`: in the
  full subcategory `Top_ANR` of finite topological spaces and metrizable ANRs, `{M → Λ}^{lr}_{ANR}`
  consists of trivial Serre fibrations and contains all trivial Hurewicz fibrations between
  metrizable ANRs.
-/

public section

namespace Papers.arxiv_2409_20464

open CategoryTheory Topology TopologicalSpace Set unitInterval

universe u

/-! ### Closed Hurewicz cofibrations and Strøm's ANR cofibration theorem -/

/-- A map `f : A → X` is a closed Hurewicz cofibration if it is a closed embedding whose range has
the homotopy extension property in `X`. -/
def IsClosedHurewiczCofibration {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (f : A → X) : Prop :=
  Topology.IsClosedEmbedding f ∧ TauCeti.HasHomotopyExtensionProperty (Set.range f)

theorem isClosedHurewiczCofibration_iff {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (f : A → X) :
    IsClosedHurewiczCofibration f ↔
      Topology.IsClosedEmbedding f ∧ TauCeti.HasHomotopyExtensionProperty (Set.range f) :=
  Iff.rfl

private theorem isAbsoluteNeighborhoodRetractForMetrizable_unitInterval :
    IsAbsoluteNeighborhoodRetractForMetrizable I :=
  isAbsoluteNeighborhoodRetractForMetrizable_of_convex (convex_Icc (0 : ℝ) 1)

/-- The cylinder extension domain `{0} × X ∪ I × S` of a closed ANR subspace `S` of a metrizable
ANR `X` is itself a metrizable ANR. -/
private theorem isAbsoluteNeighborhoodRetractForMetrizable_cylinderExtensionDomain
    {X : Type u} [TopologicalSpace X] (hX : IsAbsoluteNeighborhoodRetractForMetrizable X)
    {S : Set X} (hS_closed : IsClosed S)
    (hS : IsAbsoluteNeighborhoodRetractForMetrizable ↥S) :
    IsAbsoluteNeighborhoodRetractForMetrizable ↥(TauCeti.cylinderExtensionDomain S) := by
  have _ : MetrizableSpace X := hX.metrizableSpace
  let C : Set (I × X) := TauCeti.cylinderExtensionDomain S
  let C₁ : Set ↥C := {p : ↥C | p.1.1 = 0}
  let C₂ : Set ↥C := {p : ↥C | p.1.2 ∈ S}
  have hC₁_closed : IsClosed C₁ :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hC₂_closed : IsClosed C₂ :=
    hS_closed.preimage (continuous_snd.comp continuous_subtype_val)
  have hcov : C₁ ∪ C₂ = Set.univ := by
    ext p
    simpa [C₁, C₂, C] using TauCeti.mem_cylinderExtensionDomain_iff.mp p.2
  let e₁ : X ≃ₜ ↥C₁ :=
    { toFun := fun x ↦ ⟨⟨(0, x), TauCeti.zero_mem_cylinderExtensionDomain x⟩, rfl⟩
      invFun := fun p ↦ p.1.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨⟨t, x⟩, hp⟩, ht⟩
        have ht' : t = 0 := ht
        subst ht'
        rfl
      continuous_toFun :=
        ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _
      continuous_invFun :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val) }
  let e₂ : I × ↥S ≃ₜ ↥C₂ :=
    { toFun := fun q ↦ ⟨⟨(q.1, q.2.1), TauCeti.mem_cylinderExtensionDomain_of_mem q.2.2⟩, q.2.2⟩
      invFun := fun p ↦ (p.1.1.1, ⟨p.1.1.2, p.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk
          _).subtype_mk _
      continuous_invFun :=
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
            _) }
  let e₁₂ : ↥S ≃ₜ ↥(C₁ ∩ C₂) :=
    { toFun := fun s ↦ ⟨⟨(0, s.1), TauCeti.zero_mem_cylinderExtensionDomain s.1⟩, rfl, s.2⟩
      invFun := fun p ↦ ⟨p.1.1.2, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨⟨t, x⟩, hp⟩, ht, hx⟩
        have ht' : t = 0 := ht
        subst ht'
        rfl
      continuous_toFun :=
        ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  have hC₁ : IsAbsoluteNeighborhoodRetractForMetrizable ↥C₁ := hX.of_homeomorph e₁
  have hC₂ : IsAbsoluteNeighborhoodRetractForMetrizable ↥C₂ :=
    (isAbsoluteNeighborhoodRetractForMetrizable_unitInterval.prod hS).of_homeomorph e₂
  have hC₁₂ : IsAbsoluteNeighborhoodRetractForMetrizable ↥(C₁ ∩ C₂) := hS.of_homeomorph e₁₂
  exact isAbsoluteNeighborhoodRetractForMetrizable_of_isClosed_union
    hC₁_closed hC₂_closed hcov hC₁ hC₂ hC₁₂

/-- Every closed embedding between metrizable ANRs is a closed Hurewicz cofibration. -/
theorem isClosedHurewiczCofibration_of_anr {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hX : IsAbsoluteNeighborhoodRetractForMetrizable X)
    {f : A → X} (hf : Topology.IsClosedEmbedding f) :
    IsClosedHurewiczCofibration f := by
  refine ⟨hf, ?_⟩
  have _ : MetrizableSpace X := hX.metrizableSpace
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let S : Set X := Set.range f
  have hS_closed : IsClosed S := hf.isClosed_range
  have hS_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥S :=
    hA.of_homeomorph hf.isEmbedding.toHomeomorph
  have hC_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥(TauCeti.cylinderExtensionDomain S) :=
    isAbsoluteNeighborhoodRetractForMetrizable_cylinderExtensionDomain hX hS_closed hS_anr
  have hC_closed : IsClosed (TauCeti.cylinderExtensionDomain S) :=
    TauCeti.isClosed_cylinderExtensionDomain hS_closed
  obtain ⟨U, hU_open, hCU, r₀, hr₀⟩ := hC_anr.exists_extension hC_closed (ContinuousMap.id _)
  let V : Set X := {x : X | ∀ t : I, (t, x) ∈ U}
  have hSV : S ⊆ V := fun x hx t ↦ hCU (TauCeti.mem_cylinderExtensionDomain_of_mem hx)
  have hV_open : IsOpen V := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have htube : (Set.univ : Set I) ×ˢ ({x} : Set X) ⊆ U := by
      rintro ⟨t, y⟩ ⟨-, rfl⟩
      exact hx t
    obtain ⟨W₁, W₂, -, hW₂, h1, h2, hprod⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hU_open htube
    refine ⟨W₂, fun y hy t ↦ hprod ⟨h1 (mem_univ t), hy⟩, hW₂, h2 rfl⟩
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed hV_open.isClosed_compl
    hS_closed (disjoint_compl_left_iff_subset.mpr hSV)
  let ψ : C(X, I) := ⟨fun x ↦ ⟨φ x, hφI x⟩, φ.continuous.subtype_mk _⟩
  have hψ0 : ∀ x, x ∉ V → ψ x = 0 := fun x hx ↦ Subtype.ext (hφ0 hx)
  have hψ1 : ∀ x, x ∈ S → ψ x = 1 := fun x hx ↦ Subtype.ext (hφ1 hx)
  have hk_mem : ∀ p : I × X, (ψ p.2 * p.1, p.2) ∈ U := by
    rintro ⟨t, x⟩
    by_cases hx : x ∈ V
    · exact hx (ψ x * t)
    · rw [hψ0 x hx, zero_mul]
      exact hCU (TauCeti.zero_mem_cylinderExtensionDomain x)
  let k : C(I × X, ↥U) :=
    ⟨fun p ↦ ⟨(ψ p.2 * p.1, p.2), hk_mem p⟩,
      ((ψ.continuous.comp continuous_snd).mul continuous_fst).prodMk continuous_snd |>.subtype_mk _⟩
  let r : C(I × X, I × X) :=
    ⟨fun p ↦ (r₀ (k p)).1, continuous_subtype_val.comp (r₀.comp k).continuous⟩
  refine TauCeti.hasHomotopyExtensionProperty_of_retraction hS_closed
    (r := r) (fun p ↦ (r₀ (k p)).2) (fun p hp ↦ ?_)
  have hkp : k p = ⟨p, hCU hp⟩ := by
    apply Subtype.ext
    rcases TauCeti.mem_cylinderExtensionDomain_iff.mp hp with h0 | hxS
    · exact Prod.ext (by simp [k, h0]) rfl
    · exact Prod.ext (by simp [k, hψ1 p.2 hxS]) rfl
  change (r₀ (k p)).1 = p
  rw [hkp]
  exact congrArg Subtype.val (hr₀ ⟨p, hp⟩)

/-! ### Equivalence of closed embeddings, closed cofibrations, and `{M → Λ}^l` on ANRs -/

/-- For metrizable ANRs `A` and `X` and a continuous map `f : A ⟶ X`, being a closed embedding,
being a closed Hurewicz cofibration, and belonging to `{M → Λ}^l` are equivalent. -/
theorem coro_ANR_C {A X : TopCat.{u}}
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hX : IsAbsoluteNeighborhoodRetractForMetrizable X) (f : A ⟶ X) :
    List.TFAE
      [Topology.IsClosedEmbedding f, IsClosedHurewiczCofibration f, m5ToLambda3Prop.{u}.llp f] := by
  have _ : MetrizableSpace A := hA.metrizableSpace
  have _ : MetrizableSpace X := hX.metrizableSpace
  tfae_have 1 → 2 := isClosedHurewiczCofibration_of_anr hA hX
  tfae_have 2 → 1 := fun h ↦ h.1
  tfae_have 1 ↔ 3 := by
    rw [llp_m5ToLambda3Prop_iff]
    exact hasLiftingProperty_m5ToLambda3_iff_isClosedEmbedding_of_metrizable f
  tfae_finish

/-- For metrizable ANRs `A` and `X`, a morphism `f : A ⟶ X` is a closed Hurewicz cofibration iff
it belongs to `{M → Λ}^l`. -/
theorem isClosedHurewiczCofibration_iff_llp_m5ToLambda3_of_anr {A X : TopCat.{u}}
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hX : IsAbsoluteNeighborhoodRetractForMetrizable X) (f : A ⟶ X) :
    IsClosedHurewiczCofibration f ↔ m5ToLambda3Prop.{u}.llp f :=
  (coro_ANR_C hA hX f).out 2 3

/-! ### Trivial Hurewicz fibrations and Strøm's lifting theorem -/

/-- A morphism `p : E ⟶ B` in `TopCat.{u}` is a trivial Hurewicz fibration if it is a Hurewicz
fibration and a homotopy equivalence. -/
def IsTrivialHurewiczFibration {E B : TopCat.{u}} (p : E ⟶ B) : Prop :=
  TauCeti.IsHurewiczFibration.{u} p ∧ ∃ e : ContinuousMap.HomotopyEquiv E B, e.toFun = p.hom

theorem isTrivialHurewiczFibration_iff {E B : TopCat.{u}} (p : E ⟶ B) :
    IsTrivialHurewiczFibration p ↔
      TauCeti.IsHurewiczFibration.{u} p ∧ ∃ e : ContinuousMap.HomotopyEquiv E B, e.toFun = p.hom :=
  Iff.rfl

/-- Every trivial Hurewicz fibration admits a strict continuous section `s` together with a
fiberwise homotopy from `s ∘ p` to `id_E`. -/
private theorem exists_section_and_fiberwise_homotopy {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : IsTrivialHurewiczFibration p) :
    ∃ (s : C(B, E)) (K : C(I × E, E)),
      (∀ b, p (s b) = b) ∧
      (∀ x, K (0, x) = s (p x)) ∧
      (∀ x, K (1, x) = x) ∧
      (∀ t x, p (K (t, x)) = p x) := by
  obtain ⟨hp_fib, e, he⟩ := hp
  obtain ⟨HR⟩ := e.right_inv
  obtain ⟨GR, hGR_p, hGR_0⟩ := hp_fib.hasHomotopyLiftingProperty B e.invFun HR.toContinuousMap
    fun b ↦ by
      change HR (0, b) = p (e.invFun b)
      rw [HR.apply_zero, ContinuousMap.comp_apply, he]
  let s : C(B, E) := ⟨fun b ↦ GR (1, b), GR.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hs : ∀ b, p (s b) = b := fun b ↦ by
    have := congrFun hGR_p (1, b)
    simpa [s, HR.apply_one] using this
  obtain ⟨HL⟩ := e.left_inv
  let H₁ : (s.comp p.hom).Homotopy (e.invFun.comp e.toFun) :=
    { toFun := fun z ↦ GR (σ z.1, p z.2)
      continuous_toFun :=
        GR.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
          (p.hom.continuous.comp continuous_snd))
      map_zero_left := fun x ↦ by simp [s]
      map_one_left := fun x ↦ by
        simp [hGR_0, he] }
  let H : (s.comp p.hom).Homotopy (ContinuousMap.id E) := H₁.trans HL
  -- Open-box homotopy lifting for `Q (x, (u, t)) = p (H (max (t ()) u, x))`.
  let Box : Set (E × (I × (Unit → I))) :=
    {y | y.2 ∈ TauCeti.cylinderExtensionDomain (Cube.boundary Unit)}
  let gFun : E × (I × (Unit → I)) → E :=
    let _ := Classical.propDecidable
    fun y ↦ if y.2.1 = 0 then H (y.2.2 (), y.1)
      else if y.2.2 () = 0 then s (p (H (y.2.1, y.1)))
      else y.1
  have hg_zero : ∀ y : Box, y.1.2.1 = 0 → gFun y.1 = H (y.1.2.2 (), y.1.1) := by
    intro y hy
    simp [gFun, hy]
  have hg_left : ∀ y : Box, y.1.2.2 () = 0 → gFun y.1 = s (p (H (y.1.2.1, y.1.1))) := by
    intro y hy
    by_cases h0 : y.1.2.1 = 0
    · simp only [gFun, h0, ↓reduceIte, hy]
      have hH0 : H (0, y.1.1) = s (p y.1.1) := H.apply_zero y.1.1
      rw [hH0, hs (p y.1.1)]
    · simp [gFun, h0, hy]
  have hg_right : ∀ y : Box, y.1.2.2 () = 1 → gFun y.1 = y.1.1 := by
    intro y hy
    by_cases h0 : y.1.2.1 = 0
    · simp only [gFun, h0, ↓reduceIte, hy]
      exact H.apply_one y.1.1
    · have hne : y.1.2.2 () ≠ 0 := by rw [hy]; exact one_ne_zero
      simp [gFun, h0, hne]
  have hg_cont : Continuous (fun y : Box ↦ gFun y.1) := by
    let C₀ : Set Box := {y | y.1.2.1 = 0}
    let C₁ : Set Box := {y | y.1.2.2 () = 0}
    let C₂ : Set Box := {y | y.1.2.2 () = 1}
    have hC₀ : IsClosed C₀ :=
      isClosed_eq (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
        continuous_const
    have hC₁ : IsClosed C₁ :=
      isClosed_eq ((continuous_apply ()).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) continuous_const
    have hC₂ : IsClosed C₂ :=
      isClosed_eq ((continuous_apply ()).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) continuous_const
    have hcov : C₀ ∪ (C₁ ∪ C₂) = Set.univ := by
      ext y
      simp only [mem_union, mem_univ, iff_true, C₀, C₁, C₂, mem_ofPred_eq]
      have hy : y.1.2 ∈ TauCeti.cylinderExtensionDomain (Cube.boundary Unit) := y.2
      rw [TauCeti.mem_cylinderExtensionDomain_iff] at hy
      rcases hy with h0 | hbd
      · exact Or.inl h0
      · rcases hbd with ⟨⟨⟩, hbd⟩
        exact Or.inr hbd
    have hcont₀ : ContinuousOn (fun y : Box ↦ gFun y.1) C₀ := by
      have hbase : Continuous (fun y : Box ↦ H (y.1.2.2 (), y.1.1)) :=
        H.continuous.comp (((continuous_apply ()).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).prodMk
          (continuous_fst.comp continuous_subtype_val))
      exact hbase.continuousOn.congr fun y hy ↦ hg_zero y hy
    have hcont₁ : ContinuousOn (fun y : Box ↦ gFun y.1) C₁ := by
      have hbase : Continuous (fun y : Box ↦ s (p (H (y.1.2.1, y.1.1)))) :=
        s.continuous.comp (p.hom.continuous.comp (H.continuous.comp
          ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
            (continuous_fst.comp continuous_subtype_val))))
      exact hbase.continuousOn.congr fun y hy ↦ hg_left y hy
    have hcont₂ : ContinuousOn (fun y : Box ↦ gFun y.1) C₂ := by
      have hbase : Continuous (fun y : Box ↦ y.1.1) := continuous_fst.comp continuous_subtype_val
      exact hbase.continuousOn.congr fun y hy ↦ hg_right y hy
    rw [← continuousOn_univ, ← hcov]
    exact hcont₀.union_of_isClosed (hcont₁.union_of_isClosed hcont₂ hC₁ hC₂) hC₀ (hC₁.union hC₂)
  let fBox : C(Box, E) := ⟨fun y ↦ gFun y.1, hg_cont⟩
  have hQ_arg : Continuous (fun y : E × (I × (Unit → I)) ↦ (max (y.2.2 ()) y.2.1, y.1)) := by
    refine Continuous.prodMk ?_ continuous_fst
    exact ((continuous_apply ()).comp (continuous_snd.comp continuous_snd)).max
      (continuous_fst.comp continuous_snd)
  let Q : C(E × (I × (Unit → I)), B) :=
    ⟨fun y ↦ p (H (max (y.2.2 ()) y.2.1, y.1)),
      p.hom.continuous.comp (H.continuous.comp hQ_arg)⟩
  have h0le : ∀ a : I, (0 : I) ≤ a := fun a ↦ unitInterval.nonneg a
  have hle1 : ∀ a : I, a ≤ (1 : I) := fun a ↦ unitInterval.le_one a
  have hfBox : ∀ y : Box, p (fBox y) = Q y.1 := by
    intro y
    have hy : y.1.2 ∈ TauCeti.cylinderExtensionDomain (Cube.boundary Unit) := y.2
    rw [TauCeti.mem_cylinderExtensionDomain_iff] at hy
    rcases hy with h0 | ⟨⟨⟩, h1 | h2⟩
    · change p (gFun y.1) = p (H (max (y.1.2.2 ()) y.1.2.1, y.1.1))
      rw [hg_zero y h0, h0, max_eq_left (h0le _)]
    · change p (gFun y.1) = p (H (max (y.1.2.2 ()) y.1.2.1, y.1.1))
      rw [hg_left y h1, h1, hs, max_eq_right (h0le _)]
    · change p (gFun y.1) = p (H (max (y.1.2.2 ()) y.1.2.1, y.1.1))
      rw [hg_right y h2, h2, max_eq_left (hle1 _), H.apply_one]
      rfl
  obtain ⟨G, hG_p, hG_box⟩ :=
    (hp_fib.hasHomotopyLiftingProperty _).exists_lift_openBox fBox Q hfBox
  let K : C(I × E, E) :=
    ⟨fun z ↦ G (z.2, (1, fun _ ↦ z.1)),
      G.continuous.comp (continuous_snd.prodMk
        (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_fst)))⟩
  refine ⟨s, K, hs, fun x ↦ ?_, fun x ↦ ?_, fun t x ↦ ?_⟩
  · have hmem : (x, ((1 : I), fun _ : Unit ↦ (0 : I))) ∈ Box := by
      change ((1 : I), fun _ : Unit ↦ (0 : I)) ∈
        TauCeti.cylinderExtensionDomain (Cube.boundary Unit)
      exact TauCeti.mem_cylinderExtensionDomain_of_mem ⟨(), Or.inl rfl⟩
    have hEq := hG_box ⟨(x, (1, fun _ ↦ 0)), hmem⟩
    change G (x, (1, fun _ ↦ 0)) = s (p x)
    rw [hEq]
    change gFun (x, (1, fun _ ↦ 0)) = s (p x)
    rw [hg_left ⟨(x, (1, fun _ ↦ 0)), hmem⟩ rfl, H.apply_one]
    rfl
  · have hmem : (x, ((1 : I), fun _ : Unit ↦ (1 : I))) ∈ Box := by
      change ((1 : I), fun _ : Unit ↦ (1 : I)) ∈
        TauCeti.cylinderExtensionDomain (Cube.boundary Unit)
      exact TauCeti.mem_cylinderExtensionDomain_of_mem ⟨(), Or.inr rfl⟩
    have hEq := hG_box ⟨(x, (1, fun _ ↦ 1)), hmem⟩
    change G (x, (1, fun _ ↦ 1)) = x
    rw [hEq]
    exact hg_right ⟨(x, (1, fun _ ↦ 1)), hmem⟩ rfl
  · have hEq : p (G (x, (1, fun _ ↦ t))) = Q (x, (1, fun _ ↦ t)) :=
      congrFun hG_p (x, (1, fun _ ↦ t))
    change p (G (x, (1, fun _ ↦ t))) = p x
    rw [hEq]
    change p (H (max t 1, x)) = p x
    rw [max_eq_right (hle1 t), H.apply_one]
    rfl

/-- Strøm's lifting theorem: every closed Hurewicz cofibration has the left lifting property with
respect to every trivial Hurewicz fibration. -/
theorem hasLiftingProperty_of_isClosedHurewiczCofibration_of_isTrivialHurewiczFibration
    {A X E B : TopCat.{u}} {f : A ⟶ X} {p : E ⟶ B}
    (hf : IsClosedHurewiczCofibration f) (hp : IsTrivialHurewiczFibration p) :
    HasLiftingProperty f p := by
  obtain ⟨s, K, hs, hK0, hK1, hKp⟩ := exists_section_and_fiberwise_homotopy hp
  obtain ⟨N⟩ := TauCeti.nonempty_ndrPair_iff.mpr ⟨hf.1.isClosed_range, hf.2⟩
  let eRange : A ≃ₜ Set.range f := hf.1.isEmbedding.toHomeomorph
  rw [hasLiftingProperty_topCat_iff]
  intro t b hsq
  let t' : C(Set.range f, E) :=
    ⟨fun y ↦ t (eRange.symm y), t.hom.continuous.comp eRange.symm.continuous⟩
  have ht'_apply : ∀ a : A, t' ⟨f a, ⟨a, rfl⟩⟩ = t a := fun a ↦ by
    change t (eRange.symm ⟨f a, ⟨a, rfl⟩⟩) = t a
    have hsymm : eRange.symm ⟨f a, ⟨a, rfl⟩⟩ = a := eRange.symm_apply_apply a
    rw [hsymm]
  have ht'_p : ∀ y : Set.range f, p (t' y) = b y.1 := by
    rintro ⟨_, ⟨a, rfl⟩⟩
    rw [ht'_apply a]
    exact hsq a
  let f₀ : C(X, E) := s.comp b.hom
  let Hbase : C(I × X, B) := ⟨fun z ↦ b z.2, b.hom.continuous.comp continuous_snd⟩
  let g : C(I × Set.range f, E) :=
    ⟨fun z ↦ K (z.1, t' z.2), K.continuous.comp (continuous_fst.prodMk (t'.continuous.comp
      continuous_snd))⟩
  obtain ⟨G, hGp, -, hGA⟩ := hp.1.exists_lift_of_ndrPair N f₀ Hbase
    (fun x ↦ (hs (b x)).symm) g
    (fun τ y ↦ by
      change p (K (τ, t' y)) = b y.1
      rw [hKp, ht'_p])
    (fun y ↦ by
      change K (0, t' y) = s (b y.1)
      rw [hK0, ht'_p])
  refine ⟨TopCat.ofHom ⟨fun x ↦ G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩, fun a ↦ ?_, fun x ↦ ?_⟩
  · change G (1, f a) = t a
    rw [hGA 1 ⟨f a, ⟨a, rfl⟩⟩]
    change K (1, t' ⟨f a, ⟨a, rfl⟩⟩) = t a
    rw [ht'_apply a, hK1]
  · exact congrFun hGp (1, x)

/-! ### The full subcategory `Top_ANR` of finite spaces and metrizable ANRs -/

/-- A space in `TopCat.{u}` belongs to `Top_ANR` if it is finite or a metrizable ANR. -/
def InTopANR (X : TopCat.{u}) : Prop :=
  Finite X ∨ IsAbsoluteNeighborhoodRetractForMetrizable X

@[simp]
theorem inTopANR_iff (X : TopCat.{u}) :
    InTopANR X ↔ Finite X ∨ IsAbsoluteNeighborhoodRetractForMetrizable X :=
  Iff.rfl

/-- The left lifting class `{M → Λ}^l` computed inside the full subcategory `Top_ANR`. -/
def m5ToLambda3LlpANR : MorphismProperty TopCat.{u} :=
  fun A X f ↦ InTopANR A ∧ InTopANR X ∧ HasLiftingProperty f m5ToLambda3.{u}

/-- Characterization of membership in `m5ToLambda3LlpANR`. -/
theorem m5ToLambda3_llp_ANR_iff {A X : TopCat.{u}} (f : A ⟶ X) :
    m5ToLambda3LlpANR f ↔ InTopANR A ∧ InTopANR X ∧ HasLiftingProperty f m5ToLambda3.{u} :=
  Iff.rfl

/-- The class `{M → Λ}^{lr}_{ANR}` computed inside the full subcategory `Top_ANR`. -/
def m5ToLambda3LrANR : MorphismProperty TopCat.{u} :=
  fun E B p ↦ InTopANR E ∧ InTopANR B ∧
    ∀ ⦃A X : TopCat.{u}⦄ (f : A ⟶ X), m5ToLambda3LlpANR f → HasLiftingProperty f p

/-- Characterization of membership in `m5ToLambda3LrANR`. -/
theorem m5ToLambda3_lr_ANR_iff {E B : TopCat.{u}} (p : E ⟶ B) :
    m5ToLambda3LrANR p ↔
      InTopANR E ∧ InTopANR B ∧
        ∀ ⦃A X : TopCat.{u}⦄ (f : A ⟶ X), m5ToLambda3LlpANR f → HasLiftingProperty f p :=
  Iff.rfl

/-- Every closed `n`-disk `𝔻 n` is a metrizable ANR. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_disk (n : ℕ) :
    IsAbsoluteNeighborhoodRetractForMetrizable (TopCat.disk.{u} n) := by
  have hBall : IsAbsoluteNeighborhoodRetractForMetrizable
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_convex (convex_closedBall (0 : EuclideanSpace ℝ
      (Fin n)) 1)
  exact hBall.of_homeomorph Homeomorph.ulift.symm

/-- Every sphere `∂𝔻 n` is a metrizable ANR. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_diskBoundary (n : ℕ) :
    IsAbsoluteNeighborhoodRetractForMetrizable (TopCat.diskBoundary.{u} n) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hUniv : IsAbsoluteNeighborhoodRetractForMetrizable ↥(Set.univ : Set E) :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_convex convex_univ
  have hE : IsAbsoluteNeighborhoodRetractForMetrizable E :=
    hUniv.of_homeomorph (Homeomorph.Set.univ E)
  let W : Set E := ({0} : Set E)ᶜ
  have hW : IsAbsoluteNeighborhoodRetractForMetrizable ↥W :=
    isClosed_singleton.isOpen_compl.isAbsoluteNeighborhoodRetractForMetrizable hE
  have hRet : IsRetract ↥(Metric.sphere (0 : E) 1) ↥W := by
    refine ⟨⟨fun x ↦ ⟨x.1, fun h0 ↦ ?_⟩, continuous_subtype_val.subtype_mk _⟩,
      ⟨fun x ↦ ⟨‖x.1‖⁻¹ • x.1, ?_⟩, ?_⟩, ?_⟩
    · have hnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    · have hx0 : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
      simp [norm_smul, inv_mul_cancel₀ hx0]
    · refine ((continuous_subtype_val.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr x.2).smul
        continuous_subtype_val).subtype_mk _
    · ext x
      have hnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      simp [hnorm]
  exact (hW.of_retract hRet).of_homeomorph Homeomorph.ulift.symm

/-- Every morphism in `{M → Λ}^{lr}_{ANR}` is a trivial Serre fibration. -/
theorem isTrivialSerreFibration_of_mem_lr_ANR {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : m5ToLambda3LrANR p) : IsTrivialSerreFibration p := by
  rw [isTrivialSerreFibration_iff]
  intro n
  refine hp.2.2 (TopCat.diskBoundaryInclusion.{u} n) ⟨?_, ?_, ?_⟩
  · exact Or.inr (isAbsoluteNeighborhoodRetractForMetrizable_diskBoundary n)
  · exact Or.inr (isAbsoluteNeighborhoodRetractForMetrizable_disk n)
  · exact (isTrivialSerreFibration_iff _).mp isTrivialSerreFibration_m5ToLambda3 n

/-- In a finite topological space, every fiber of a continuous map into a `T₁` space is clopen. -/
private theorem isClopen_preimage_singleton_of_finite {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] [Finite Y] [T1Space Z]
    {g : Y → Z} (hg : Continuous g) (z : Z) : IsClopen (g ⁻¹' {z}) := by
  have hcl : ∀ w : Z, IsClosed (g ⁻¹' {w}) := fun w ↦ isClosed_singleton.preimage hg
  refine ⟨hcl z, ?_⟩
  rw [← isClosed_compl_iff]
  have hcompl : (g ⁻¹' {z})ᶜ = ⋃ w ∈ Set.range g \ {z}, g ⁻¹' {w} := by
    ext y
    simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_sdiff, mem_range,
      exists_prop]
    constructor
    · intro hne
      exact ⟨g y, ⟨⟨y, rfl⟩, hne⟩, rfl⟩
    · rintro ⟨w, ⟨-, hwz⟩, rfl⟩
      exact hwz
  rw [hcompl]
  exact ((Set.finite_range g).sdiff).isClosed_biUnion fun w _ ↦ hcl w

/-- Lifting a morphism between finite spaces in `{M → Λ}^l` against a map between `T₁` spaces
admitting a continuous section. -/
private theorem hasLiftingProperty_of_finite_finite {A X E B : TopCat.{u}}
    [Finite A] [Finite X] [T1Space E] [T1Space B]
    {f : A ⟶ X} {p : E ⟶ B} (hf : HasLiftingProperty f m5ToLambda3.{u})
    (s : C(B, E)) (hs : ∀ b, p (s b) = b) : HasLiftingProperty f p := by
  classical
  rw [hasLiftingProperty_topCat_iff]
  intro t b hsq
  have hclop_t : ∀ e : E, IsClopen (t ⁻¹' {e}) :=
    isClopen_preimage_singleton_of_finite t.hom.continuous
  have hclop_b : ∀ y : B, IsClopen (b ⁻¹' {y}) :=
    isClopen_preimage_singleton_of_finite b.hom.continuous
  have hV_ex : ∀ e : E, ∃ V : Set X, IsClopen V ∧ f ⁻¹' V = t ⁻¹' {e} := fun e ↦
    clopen_pullback_of_hasLiftingProperty_m5ToLambda3_of_finite hf (hclop_t e)
  choose V hV_clop hV_pre using hV_ex
  let W : E → Set X := fun e ↦
    (V e \ ⋃ e' ∈ Set.range t \ {e}, V e') ∩ b ⁻¹' {p e}
  have hW_clop : ∀ e : E, IsClopen (W e) := fun e ↦ by
    have hunion : IsClopen (⋃ e' ∈ Set.range t \ {e}, V e') :=
      ((Set.finite_range t).sdiff).isClopen_biUnion fun e' _ ↦ hV_clop e'
    exact ((hV_clop e).diff hunion).inter (hclop_b (p e))
  have hW_disj : ∀ {e₁ e₂ : E}, e₁ ∈ Set.range t → e₂ ∈ Set.range t → e₁ ≠ e₂ →
      Disjoint (W e₁) (W e₂) := by
    intro e₁ e₂ _ he₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₁.1.2 (mem_biUnion ⟨he₂, hne.symm⟩ hx₂.1.1)
  have hfW : ∀ a : A, f a ∈ W (t a) := fun a ↦ by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change a ∈ f ⁻¹' V (t a)
      rw [hV_pre (t a)]
      rfl
    · simp only [mem_iUnion, mem_sdiff, mem_singleton_iff, exists_prop, not_exists, not_and]
      rintro e' ⟨-, hne⟩ hmem
      have ha : a ∈ t ⁻¹' {e'} := by rwa [← hV_pre e']
      exact hne ha.symm
    · exact (hsq a).symm
  let Uall : Set X := ⋃ e ∈ Set.range t, W e
  have hUall_clop : IsClopen Uall :=
    (Set.finite_range t).isClopen_biUnion fun e _ ↦ hW_clop e
  let hFun : X → E := fun x ↦
    if hx : ∃ e ∈ Set.range t, x ∈ W e then hx.choose else s (b x)
  have hh_on_W : ∀ {e : E}, e ∈ Set.range t → ∀ {x : X}, x ∈ W e → hFun x = e := by
    intro e he x hx
    have hex : ∃ e' ∈ Set.range t, x ∈ W e' := ⟨e, he, hx⟩
    have hspec := hex.choose_spec
    simp only [hFun, hex, ↓reduceDIte]
    by_contra hne
    exact disjoint_left.mp (hW_disj hspec.1 he hne) hspec.2 hx
  have hh_not_Uall : ∀ {x : X}, x ∉ Uall → hFun x = s (b x) := by
    intro x hx
    have hnot : ¬ ∃ e ∈ Set.range t, x ∈ W e := fun ⟨e, he, hxe⟩ ↦ hx (mem_biUnion he hxe)
    simp only [hFun, hnot, ↓reduceDIte]
  have hh_cont : Continuous hFun := by
    rw [continuous_def]
    intro O hO
    have hpre : hFun ⁻¹' O =
        (⋃ e ∈ Set.range t, if e ∈ O then W e else ∅) ∪ (Uallᶜ ∩ (s ∘ b) ⁻¹' O) := by
      ext x
      by_cases hx : x ∈ Uall
      · rcases mem_iUnion₂.mp hx with ⟨e, he, hxe⟩
        have hEq : hFun x = e := hh_on_W he hxe
        simp only [mem_preimage, hEq, mem_union, mem_iUnion, exists_prop, mem_inter_iff,
          mem_compl_iff, hx, not_true_eq_false, false_and, or_false]
        constructor
        · intro heO
          exact ⟨e, he, by simp [heO, hxe]⟩
        · rintro ⟨e', he', hx'⟩
          by_cases he'O : e' ∈ O
          · simp only [he'O, ↓reduceIte] at hx'
            have heq : e' = e := by
              by_contra hne
              exact disjoint_left.mp (hW_disj he' he hne) hx' hxe
            rwa [← heq]
          · simp [he'O] at hx'
      · have hEq : hFun x = s (b x) := hh_not_Uall hx
        have hnotU : x ∉ ⋃ e ∈ Set.range t, if e ∈ O then W e else ∅ := by
          intro hmem
          rcases mem_iUnion₂.mp hmem with ⟨e, he, hxe⟩
          by_cases heO : e ∈ O
          · simp only [heO, ↓reduceIte] at hxe
            exact hx (mem_biUnion he hxe)
          · simp [heO] at hxe
        constructor
        · intro hxO
          exact Or.inr ⟨hx, by simpa [hEq] using hxO⟩
        · rintro (hmem | ⟨-, hxO⟩)
          · exact False.elim (hnotU hmem)
          · change hFun x ∈ O
            rw [hEq]
            exact hxO
    rw [hpre]
    refine IsOpen.union ?_ ?_
    · refine isOpen_biUnion fun e _ ↦ ?_
      split_ifs
      · exact (hW_clop e).isOpen
      · exact isOpen_empty
    · exact hUall_clop.isClosed.isOpen_compl.inter
        (hO.preimage (s.continuous.comp b.hom.continuous))
  refine ⟨TopCat.ofHom ⟨hFun, hh_cont⟩, fun a ↦ ?_, fun x ↦ ?_⟩
  · exact hh_on_W ⟨a, rfl⟩ (hfW a)
  · by_cases hx : x ∈ Uall
    · rcases mem_iUnion₂.mp hx with ⟨e, he, hxe⟩
      change p (hFun x) = b x
      rw [hh_on_W he hxe]
      exact hxe.2.symm
    · change p (hFun x) = b x
      rw [hh_not_Uall hx]
      exact hs (b x)

/-- Characteristic map into `M5` sending a clopen subset `U` to `M5.x` and `Uᶜ` to `M5.u`. -/
private noncomputable def clopenToM5 {A : Type u} [TopologicalSpace A] {U : Set A}
    (hU : IsClopen U) : TopCat.of A ⟶ m5Top.{u} :=
  let _ := Classical.propDecidable
  TopCat.ofHom ⟨fun a ↦ ULift.up (if a ∈ U then M5.x else M5.u), by
    refine continuous_uliftUp.comp ?_
    rw [continuous_to_m5_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (fun a : A ↦ if a ∈ U then M5.x else M5.u) ⁻¹' {M5.a} = ∅ := by
        ext a; by_cases h : a ∈ U <;> simp [h]
      rw [this]; exact isClosed_empty
    · have : (fun a : A ↦ if a ∈ U then M5.x else M5.u) ⁻¹' {M5.b} = ∅ := by
        ext a; by_cases h : a ∈ U <;> simp [h]
      rw [this]; exact isClosed_empty
    · have : (fun a : A ↦ if a ∈ U then M5.x else M5.u) ⁻¹' {M5.a, M5.u} = Uᶜ := by
        ext a; by_cases h : a ∈ U <;> simp [h]
      rw [this]; exact hU.isClosed.isOpen_compl
    · have : (fun a : A ↦ if a ∈ U then M5.x else M5.u) ⁻¹' {M5.b, M5.v} = ∅ := by
        ext a; by_cases h : a ∈ U <;> simp [h]
      rw [this]; exact isOpen_empty⟩

/-- If `A` is `T₁` and `f : A ⟶ X` satisfies `f ⋧ (M → Λ)`, then `f` is injective. -/
private theorem injective_of_hasLiftingProperty_m5ToLambda3_of_t1Space {A X : TopCat.{u}}
    [T1Space A] {f : A ⟶ X} (hf : HasLiftingProperty f m5ToLambda3.{u}) :
    Function.Injective f := by
  classical
  rw [hasLiftingProperty_topCat_iff] at hf
  intro a₁ a₂ hEq
  let t : A ⟶ m5Top.{u} :=
    TopCat.ofHom ⟨fun a ↦ ULift.up (if a = a₁ then M5.x else M5.u), by
      refine continuous_uliftUp.comp ?_
      rw [continuous_to_m5_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : (fun a : A ↦ if a = a₁ then M5.x else M5.u) ⁻¹' {M5.a} = ∅ := by
          ext a; by_cases h : a = a₁ <;> simp [h]
        rw [this]; exact isClosed_empty
      · have : (fun a : A ↦ if a = a₁ then M5.x else M5.u) ⁻¹' {M5.b} = ∅ := by
          ext a; by_cases h : a = a₁ <;> simp [h]
        rw [this]; exact isClosed_empty
      · have : (fun a : A ↦ if a = a₁ then M5.x else M5.u) ⁻¹' {M5.a, M5.u} = ({a₁} : Set A)ᶜ := by
          ext a; by_cases h : a = a₁ <;> simp [h]
        rw [this]; exact isClosed_singleton.isOpen_compl
      · have : (fun a : A ↦ if a = a₁ then M5.x else M5.u) ⁻¹' {M5.b, M5.v} = ∅ := by
          ext a; by_cases h : a = a₁ <;> simp [h]
        rw [this]; exact isOpen_empty⟩
  let b : X ⟶ lambda3Top.{u} := TopCat.ofHom ⟨fun _ ↦ ULift.up Lambda3.u, continuous_const⟩
  obtain ⟨l, hl, -⟩ := hf t b fun a ↦ by
    change m5ToLambda3 (ULift.up (if a = a₁ then M5.x else M5.u)) = ULift.up Lambda3.u
    by_cases h : a = a₁
    · simp only [h, ↓reduceIte]; rw [m5ToLambda3_apply]
    · simp only [h, ↓reduceIte]; rw [m5ToLambda3_apply]
  have h1 : l (f a₁) = ULift.up M5.x := by
    rw [hl a₁]
    change ULift.up (if a₁ = a₁ then M5.x else M5.u) = ULift.up M5.x
    simp
  have h2 : l (f a₂) = ULift.up (if a₂ = a₁ then M5.x else M5.u) := hl a₂
  rw [← hEq, h1] at h2
  by_contra hne
  have hne' : a₂ ≠ a₁ := fun h ↦ hne h.symm
  simp [hne'] at h2

/-- Every finite metrizable discrete space is a metrizable ANR. -/
private theorem isAbsoluteNeighborhoodRetractForMetrizable_of_finite_discrete
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [DiscreteTopology Y] :
    IsAbsoluteNeighborhoodRetractForMetrizable Y := by
  have hPt : IsAbsoluteNeighborhoodRetractForMetrizable ↥({(0 : ℝ)} : Set ℝ) :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_convex (convex_singleton (0 : ℝ))
  refine isAbsoluteNeighborhoodRetractForMetrizable_of_pairwise_disjoint_isOpen_iUnion
    (U := fun y : Y ↦ {y}) (fun _ ↦ isOpen_discrete _)
    (fun _ _ hne ↦ disjoint_singleton.mpr hne) (iUnion_of_singleton _) fun y ↦ ?_
  let e : ↥({(0 : ℝ)} : Set ℝ) ≃ₜ ↥({y} : Set Y) :=
    { toFun := fun _ ↦ ⟨y, rfl⟩
      invFun := fun _ ↦ ⟨0, rfl⟩
      left_inv := fun z ↦ Subtype.ext (Set.mem_singleton_iff.mp z.2).symm
      right_inv := fun z ↦ Subtype.ext (Set.mem_singleton_iff.mp z.2).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact hPt.of_homeomorph e

/-- Every trivial Hurewicz fibration between metrizable ANRs belongs to `{M → Λ}^{lr}_{ANR}`. -/
theorem mem_lr_ANR_of_isTrivialHurewiczFibration {E B : TopCat.{u}} {p : E ⟶ B}
    (hE : IsAbsoluteNeighborhoodRetractForMetrizable E)
    (hB : IsAbsoluteNeighborhoodRetractForMetrizable B)
    (hp : IsTrivialHurewiczFibration p) : m5ToLambda3LrANR p := by
  have _ : MetrizableSpace E := hE.metrizableSpace
  have _ : MetrizableSpace B := hB.metrizableSpace
  obtain ⟨s, -, hs, -, -, -⟩ := exists_section_and_fiberwise_homotopy hp
  refine ⟨Or.inr hE, Or.inr hB, fun A X f ⟨hA, hX, hf⟩ ↦ ?_⟩
  rcases hA with hA_fin | hA_anr <;> rcases hX with hX_fin | hX_anr
  · -- Case 1: `(Finite A, Finite X)`.
    exact hasLiftingProperty_of_finite_finite hf s hs
  · -- Case 2: `(Finite A, ANR X)`.
    have _ : MetrizableSpace X := hX_anr.metrizableSpace
    let S : Set X := Set.range f
    have hS_fin : S.Finite := Set.finite_range f
    have hS_closed : IsClosed S := hS_fin.isClosed
    have _ : Finite ↥S := hS_fin.to_subtype
    have _ : DiscreteTopology ↥S := Finite.instDiscreteTopology
    have hS_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥S :=
      isAbsoluteNeighborhoodRetractForMetrizable_of_finite_discrete
    let incl : TopCat.of ↥S ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have hincl_cofib : IsClosedHurewiczCofibration incl :=
      isClosedHurewiczCofibration_of_anr hS_anr hX_anr hS_closed.isClosedEmbedding_subtypeVal
    have hincl_lift : HasLiftingProperty incl p :=
      hasLiftingProperty_of_isClosedHurewiczCofibration_of_isTrivialHurewiczFibration
        hincl_cofib hp
    rw [hasLiftingProperty_topCat_iff] at hf hincl_lift ⊢
    intro t b hsq
    have hfactor : ∀ a₁ a₂ : A, f a₁ = f a₂ → t a₁ = t a₂ := by
      intro a₁ a₂ hEq
      by_contra hne
      let U : Set A := t ⁻¹' {t a₁}
      have hU : IsClopen U := isClopen_preimage_singleton_of_finite t.hom.continuous (t a₁)
      let t₀ : A ⟶ m5Top.{u} := clopenToM5 hU
      let b₀ : X ⟶ lambda3Top.{u} := TopCat.ofHom ⟨fun _ ↦ ULift.up Lambda3.u, continuous_const⟩
      obtain ⟨l, hl, -⟩ := hf t₀ b₀ fun a ↦ by
        classical
        change m5ToLambda3 (ULift.up (if a ∈ U then M5.x else M5.u)) = ULift.up Lambda3.u
        by_cases h : a ∈ U
        · simp only [h, ↓reduceIte]; rw [m5ToLambda3_apply]
        · simp only [h, ↓reduceIte]; rw [m5ToLambda3_apply]
      have h1 : l (f a₁) = ULift.up M5.x := by
        classical
        rw [hl a₁]
        have ha₁ : a₁ ∈ U := rfl
        change ULift.up (if a₁ ∈ U then M5.x else M5.u) = ULift.up M5.x
        simp [ha₁]
      have h2 : l (f a₂) = ULift.up M5.u := by
        classical
        rw [hl a₂]
        have ha₂ : a₂ ∉ U := fun h ↦ hne h.symm
        change ULift.up (if a₂ ∈ U then M5.x else M5.u) = ULift.up M5.u
        simp [ha₂]
      rw [hEq, h2] at h1
      simp at h1
    let t' : TopCat.of ↥S ⟶ E :=
      TopCat.ofHom ⟨fun y ↦ t y.2.choose, continuous_of_discreteTopology⟩
    have ht'_apply : ∀ a : A, t' ⟨f a, ⟨a, rfl⟩⟩ = t a := fun a ↦
      hfactor _ a (⟨f a, ⟨a, rfl⟩⟩ : ↥S).2.choose_spec
    have ht'_sq : ∀ y : ↥S, p (t' y) = b (incl y) := fun y ↦ by
      change p (t y.2.choose) = b y.1
      rw [hsq y.2.choose, y.2.choose_spec]
    obtain ⟨h, hh1, hh2⟩ := hincl_lift t' b ht'_sq
    exact ⟨h, fun a ↦ (hh1 ⟨f a, ⟨a, rfl⟩⟩).trans (ht'_apply a), hh2⟩
  · -- Case 3: `(ANR A, Finite X)`.
    have _ : MetrizableSpace A := hA_anr.metrizableSpace
    have hinj : Function.Injective f := injective_of_hasLiftingProperty_m5ToLambda3_of_t1Space hf
    have _ : Finite A := Finite.of_injective f hinj
    exact hasLiftingProperty_of_finite_finite hf s hs
  · -- Case 4: `(ANR A, ANR X)`.
    have hf_cofib : IsClosedHurewiczCofibration f :=
      (isClosedHurewiczCofibration_iff_llp_m5ToLambda3_of_anr hA_anr hX_anr f).mpr
        ((llp_m5ToLambda3Prop_iff f).mpr hf)
    exact hasLiftingProperty_of_isClosedHurewiczCofibration_of_isTrivialHurewiczFibration
      hf_cofib hp

/-- Concrete non-degenerate witness for `IsClosedHurewiczCofibration`: the boundary inclusion
`∂𝔻 1 ⟶ 𝔻 1`. -/
theorem isClosedHurewiczCofibration_diskBoundaryInclusion_one :
    IsClosedHurewiczCofibration (TopCat.diskBoundaryInclusion.{0} 1) :=
  isClosedHurewiczCofibration_of_anr
    (isAbsoluteNeighborhoodRetractForMetrizable_diskBoundary 1)
    (isAbsoluteNeighborhoodRetractForMetrizable_disk 1)
    (isClosedEmbedding_diskBoundaryInclusion 1)

/-- Concrete non-degenerate witness for `IsTrivialHurewiczFibration`: the first projection
`I × I ⟶ I`. -/
theorem isTrivialHurewiczFibration_fst_unitInterval :
    IsTrivialHurewiczFibration
      (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (I × I) ⟶ TopCat.of I) := by
  refine ⟨TauCeti.isHurewiczFibration_fst I, ?_⟩
  let f : C(I × I, I) := ⟨Prod.fst, continuous_fst⟩
  let g : C(I, I × I) := ⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩
  let H : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id (I × I)) :=
    { toFun := fun (s, p) ↦
        (p.1, ⟨(s : ℝ) * (p.2 : ℝ), by
          have hs0 : (0 : ℝ) ≤ s := s.2.1
          have hs1 : (s : ℝ) ≤ 1 := s.2.2
          have hp0 : (0 : ℝ) ≤ p.2 := p.2.2.1
          have hp1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
          exact ⟨mul_nonneg hs0 hp0, by nlinarith⟩⟩)
      continuous_toFun := by
        refine (continuous_fst.comp continuous_snd).prodMk ?_
        exact Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))) _
      map_zero_left := fun p ↦ by
        ext <;> simp [f, g]
      map_one_left := fun p ↦ by
        ext <;> simp }
  exact ⟨⟨f, g, ⟨H⟩, ContinuousMap.Homotopic.refl _⟩, rfl⟩

end Papers.arxiv_2409_20464

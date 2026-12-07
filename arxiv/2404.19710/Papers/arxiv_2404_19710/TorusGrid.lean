module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v3), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2404_19710.IntegralHomology
public import Papers.arxiv_2404_19710.TorusWitnesses
public import TauCeti.Geometry.Sphere.Circle

/-!
# Disjoint Torus Grids and the Table 3 Counterexample in Appendix Section 6.4

This module constructs arbitrary finite grids `torus2Grid p q` of $n \ge 1$ disjoint inner loops
$S^1 \times \{q_i\}$ and $m \ge 1$ disjoint outer loops $\{p_j\} \times S^1$ inside `torus2`
$= S^1 \times S^1$, computes their exact singular homology and relative homology rank profile via
induction on $n$ and Mayer–Vietoris, and exhibits the concrete $(2, 2)$ counterexample to the
printed Table 3 formula of Beshkov and Einevoll (`arXiv:2404.19710v3`) under standard Lean axioms:

1. **Circle complements and midpoint deformation retractions**: homeomorphisms between `S¹`
   punctured at $m \ge 1$ distinct points and `Fin m × Set.Ioo (0 : ℝ) 1`, their exact homology
   ($b_0 = m$, $H_{\ge 1} = 0$), and an alternating family of midpoints `r : Fin m → S¹` together
   with a deformation retraction of `(Set.range r)ᶜ` onto `Set.range p`.
2. **Disjoint torus grids (`torus2Grid`)**: by induction on the number of inner loops
   $0 \le k \le n$ starting from $m$ disjoint outer loops ($b_0 = m, b_1 = m$) and adjoining one
   inner loop at a time via `singularHomology_mayerVietoris_rank_step`, we prove
   $b_0(\mathrm{torus2Grid}\, p\, q) = 1$, $b_1(\mathrm{torus2Grid}\, p\, q) = nm + 1$,
   $H_{\ge 2} = 0$, $r_1 = 2$, and relative homology rank profile `(0, n * m)`
   (`torus2Grid_relativeHomologyRankProfile`).
3. **Concrete $(2, 2)$ Table 3 discrepancy witness (`torus2Grid_2_2_counterexample`)**: taking two
   antipodal points `{eastPoint, westPoint}` in each coordinate produces a concrete `2 × 2` disjoint
   grid in $T^2$ with $(H_1, H_2) = (0, 4) \ne (0, 3)$.

## Main declarations

* `Papers.arxiv_2404_19710.sphereOneHomeomorphUnitAddCircle`
* `Papers.arxiv_2404_19710.sphereComplHomeomorph`
* `Papers.arxiv_2404_19710.torus2Grid`
* `Papers.arxiv_2404_19710.torus2Grid_homology`
* `Papers.arxiv_2404_19710.torus2Grid_relativeHomologyRankProfile`
* `Papers.arxiv_2404_19710.torus2Grid_2_2_counterexample`

## Source correspondence

* Appendix Section 6.4, Table 3 (lines 425, 460–471): genuine disjoint-grid realization yielding
  $(0, nm)$ and the concrete $(2, 2)$ counterexample to the printed $(0, n + m - 1)$ formula.
-/

public section

namespace Papers.arxiv_2404_19710

open CategoryTheory Limits AlgebraicTopology
open scoped unitInterval

/-! ### 1. Circle Complements, Intervals, and Midpoint Retractions -/

/-- Canonical homeomorphism `TopCat.sphere.{0} 1 ≃ₜ UnitAddCircle`. -/
noncomputable def sphereOneHomeomorphUnitAddCircle :
    TopCat.sphere.{0} 1 ≃ₜ UnitAddCircle :=
  TauCeti.sphereOneHomeomorphCircle.trans
    (Homeomorph.ulift.trans (AddCircle.homeomorphCircle one_ne_zero).symm)

private noncomputable def gridPair (x y : TopCat.sphere.{0} 1) : torus2 := ![x, y]

private noncomputable def unitAddCirclePuncturedIoo (a : ℝ) :
    {z : UnitAddCircle // z ≠ (a : UnitAddCircle)} ≃ₜ Set.Ioo a (a + 1) where
  toFun z := ⟨(AddCircle.equivIco (1 : ℝ) a z.1 : ℝ),
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_target' z.2⟩
  invFun x := ⟨(x.1 : UnitAddCircle),
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_source' x.2⟩
  left_inv z := Subtype.ext ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).right_inv' z.2)
  right_inv x := Subtype.ext ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).left_inv' x.2)
  continuous_toFun :=
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).continuousOn_invFun.comp_continuous
      continuous_subtype_val fun z ↦ z.2).subtype_mk _
  continuous_invFun :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val).subtype_mk _

private theorem unitAddCirclePuncturedIoo_symm_coe (a : ℝ) (x : Set.Ioo a (a + 1)) :
    ((unitAddCirclePuncturedIoo a).symm x : UnitAddCircle) = (x.1 : UnitAddCircle) := rfl

private theorem continuous_of_discrete_fst {α X Y : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace X] [TopologicalSpace Y]
    {f : α → X → Y} (hf : ∀ a, Continuous (f a)) :
    Continuous (fun p : α × X ↦ f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hmem : {q : α × X | q.1 = p.1} ∈ nhds p :=
    ((isOpen_discrete {p.1}).preimage continuous_fst).mem_nhds rfl
  refine ((hf p.1).comp continuous_snd).continuousAt.congr ?_
  filter_upwards [hmem] with q hq
  simp [hq]

private theorem exists_unique_fin_interval {m : ℕ} {w : Fin (m + 1) → ℝ} (hw : StrictMono w)
    {x : ℝ} (h0 : w 0 < x) (hm : x < w (Fin.last m)) (hne : ∀ k : Fin (m + 1), x ≠ w k) :
    ∃! j : Fin m, w j.castSucc < x ∧ x < w j.succ := by
  have hex : ∃ j : Fin m, w j.castSucc < x ∧ x < w j.succ := by
    induction m with
    | zero => exact absurd (h0.trans hm) (lt_irrefl _)
    | succ m ih =>
      rcases lt_or_gt_of_ne (hne (Fin.last m).castSucc) with hlt | hgt
      · have hw' : StrictMono (fun i : Fin (m + 1) ↦ w i.castSucc) :=
          fun _ _ hab ↦ hw hab
        obtain ⟨j, hj1, hj2⟩ := ih hw' h0 hlt (fun k ↦ hne k.castSucc)
        exact ⟨j.castSucc, hj1, hj2⟩
      · refine ⟨Fin.last m, hgt, ?_⟩
        simpa using hm
  rcases hex with ⟨j, hj⟩
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne_j
  rcases lt_or_gt_of_ne hne_j with hlt | hgt
  · have hle : w j'.succ ≤ w j.castSucc := hw.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hj.1, hj'.2]
  · have hle : w j.succ ≤ w j'.castSucc := hw.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [hj.2, hj'.1]

private theorem interval_convex_mem_Ioo {u v x y : ℝ} (hu : u < x) (hx : x < v)
    (hy1 : u < y) (hy2 : y < v) (t : unitInterval) :
    u < (1 - (t : ℝ)) * x + (t : ℝ) * y ∧ (1 - (t : ℝ)) * x + (t : ℝ) * y < v := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
  by_cases ht : (t : ℝ) = 0
  · simp [ht, hu, hx]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hlow : 0 < (1 - (t : ℝ)) * (x - u) + (t : ℝ) * (y - u) :=
      add_pos_of_nonneg_of_pos (mul_nonneg h1t (sub_pos.mpr hu).le)
        (mul_pos htpos (sub_pos.mpr hy1))
    have hhigh : 0 < (1 - (t : ℝ)) * (v - x) + (t : ℝ) * (v - y) :=
      add_pos_of_nonneg_of_pos (mul_nonneg h1t (sub_pos.mpr hx).le)
        (mul_pos htpos (sub_pos.mpr hy2))
    have hlow_eq : (1 - (t : ℝ)) * x + (t : ℝ) * y - u =
        (1 - (t : ℝ)) * (x - u) + (t : ℝ) * (y - u) := by ring
    have hhigh_eq : v - ((1 - (t : ℝ)) * x + (t : ℝ) * y) =
        (1 - (t : ℝ)) * (v - x) + (t : ℝ) * (v - y) := by ring
    constructor <;> linarith

/-- Any subspace `A ⊆ Z` homeomorphic to `Fin d × Set.Ioo (0 : ℝ) 1` has `H₀(A; R)` free of rank
`d` and `H_k(A; R) = 0` for `k ≥ 1` over any PID `R`. -/
theorem subspaceHomology_of_homeomorph_fin_prod_Ioo {R : Type} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] {Z : TopCat.{0}} {A : Set Z} {d : ℕ}
    (e : A ≃ₜ Fin d × Set.Ioo (0 : ℝ) 1) :
    Module.Free R (subspaceHomology R A 0) ∧
      Module.Finite R (subspaceHomology R A 0) ∧
      Module.finrank R (subspaceHomology R A 0) = d ∧
      (∀ k ≥ 1, IsZero (subspaceHomology R A k)) := by
  let Y := TopCat.of (Fin d × Set.Ioo (0 : ℝ) 1)
  have : ContractibleSpace (Set.Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  let S : Finset (Fin d) → Set Y := fun s ↦ {u | u.1 ∈ s}
  have hS_closed : ∀ s : Finset (Fin d), IsClosed (S s) := fun s ↦ by
    have : IsClosed (s : Set (Fin d)) := s.finite_toSet.isClosed
    exact this.preimage continuous_fst
  have hS_hom : ∀ s : Finset (Fin d),
      Module.Free R (subspaceHomology R (S s) 0) ∧
        Module.Finite R (subspaceHomology R (S s) 0) ∧
        Module.finrank R (subspaceHomology R (S s) 0) = s.card ∧
        (∀ k ≥ 1, IsZero (subspaceHomology R (S s) k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hEmp : IsEmpty (TopCat.of ↥(S ∅)) := ⟨fun ⟨u, hu⟩ ↦ by simp [S] at hu⟩
      have hz0 := isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp 0
      have : Subsingleton (subspaceHomology R (S ∅) 0) :=
        ModuleCat.isZero_iff_subsingleton.mp hz0
      refine ⟨inferInstance, Module.Finite.of_finite, ?_, fun k _ ↦
        isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp k⟩
      simp [Module.finrank_zero_of_subsingleton]
    | @insert i s hi ih =>
      have hSu : S (insert i s) = {u : Y | u.1 = i} ∪ S s := by
        ext u; simp [S]
      have hC_cl : IsClosed ({u : Y | u.1 = i} : Set Y) :=
        isClosed_eq continuous_fst continuous_const
      have hDisj : Disjoint ({u : Y | u.1 = i} : Set Y) (S s) := by
        rw [Set.disjoint_left]
        intro u hu1 hu2
        exact hi (hu1 ▸ hu2)
      let eI : ↥({u : Y | u.1 = i} : Set Y) ≃ₜ Set.Ioo (0 : ℝ) 1 :=
        { toFun := fun u ↦ u.1.2
          invFun := fun t ↦ ⟨(i, t), rfl⟩
          left_inv := fun u ↦ Subtype.ext (Prod.ext u.2.symm rfl)
          right_inv := fun _ ↦ rfl
          continuous_toFun := continuous_snd.comp continuous_subtype_val
          continuous_invFun := (Continuous.prodMk continuous_const continuous_id).subtype_mk _ }
      have : ContractibleSpace ↥({u : Y | u.1 = i} : Set Y) := eI.contractibleSpace
      rcases subspaceHomology_of_contractible_pid R ({u : Y | u.1 = i} : Set Y) with
        ⟨hI0fr, hI0f, hI0, hIZ, _⟩
      rcases ih with ⟨hs0fr, hs0f, hs0, hsZ⟩
      have : Module.Free R (subspaceHomology R ({u : Y | u.1 = i} : Set Y) 0) := hI0fr
      have : Module.Finite R (subspaceHomology R ({u : Y | u.1 = i} : Set Y) 0) := hI0f
      have : Module.Free R (subspaceHomology R (S s) 0) := hs0fr
      have : Module.Finite R (subspaceHomology R (S s) 0) := hs0f
      rcases subspaceHomology_union_pid R hC_cl (hS_closed s) hDisj 0 with
        ⟨hu0fr, hu0f, hu0⟩
      rw [hSu]
      refine ⟨hu0fr, hu0f, ?_, fun k hk ↦ ?_⟩
      · rw [hu0, hI0, hs0, Finset.card_insert_of_notMem hi]; omega
      · exact isZero_subspaceHomology_union_of_isClosed_disjoint R hC_cl (hS_closed s) hDisj k
          (hIZ k hk) (hsZ k hk)
  rcases hS_hom Finset.univ with ⟨hu0fr, hu0f, hu0, huZ⟩
  let eUniv : A ≃ₜ ↥(S Finset.univ) :=
    e.trans
      { toFun := fun y ↦ ⟨y, Finset.mem_univ y.1⟩
        invFun := fun y ↦ y.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
  let iso0 : subspaceHomology R A 0 ≅ subspaceHomology R (S Finset.univ) 0 :=
    eUniv.toHomotopyEquiv.singularHomologyIso (ModuleCat.of R R) 0
  have : Module.Free R (subspaceHomology R (S Finset.univ) 0) := hu0fr
  have : Module.Finite R (subspaceHomology R (S Finset.univ) 0) := hu0f
  refine ⟨Module.Free.of_equiv iso0.symm.toLinearEquiv,
    Module.Finite.equiv iso0.symm.toLinearEquiv, ?_, fun k hk ↦ ?_⟩
  · rw [iso0.toLinearEquiv.finrank_eq, hu0, Finset.card_fin]
  · exact (huZ k hk).of_iso (eUniv.toHomotopyEquiv.singularHomologyIso (ModuleCat.of R R) k)

private structure CutProfile {m : ℕ} (hm : 1 ≤ m) (p : Fin m → TopCat.sphere.{0} 1)
    (hp : Function.Injective p) where
  a : ℝ
  ha : (a : UnitAddCircle) = sphereOneHomeomorphUnitAddCircle (p ⟨0, hm⟩)
  hne0 : ∀ j : Fin (m - 1),
    sphereOneHomeomorphUnitAddCircle (p ⟨j.1 + 1, by omega⟩) ≠ (a : UnitAddCircle)
  c : Fin (m - 1) → ℝ
  hc_def : ∀ j, c j = (unitAddCirclePuncturedIoo a
    ⟨sphereOneHomeomorphUnitAddCircle (p ⟨j.1 + 1, by omega⟩), hne0 j⟩ : ℝ)
  pt : Fin (m - 1) ↪o ℝ
  cuts : Fin (m + 1) → ℝ
  cuts0 : cuts 0 = a
  cutsm : cuts (Fin.last m) = a + 1
  cuts_strict : StrictMono cuts
  cuts_mid_eq : ∀ k : Fin (m - 1), cuts ⟨k.1 + 1, by omega⟩ = pt k
  pt_coe : ∀ k : Fin (m - 1),
    ∃ l : Fin m, l.1 ≠ 0 ∧ (pt k : UnitAddCircle) = sphereOneHomeomorphUnitAddCircle (p l)
  pt_surj : ∀ j : Fin (m - 1), ∃ k : Fin (m - 1), pt k = c j

private noncomputable def buildCutProfile {m : ℕ} (hm : 1 ≤ m)
    (p : Fin m → TopCat.sphere.{0} 1) (hp : Function.Injective p) :
    CutProfile hm p hp := by
  let e₀ := sphereOneHomeomorphUnitAddCircle
  let a : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (e₀ (p ⟨0, hm⟩)) : ℝ)
  have ha : (a : UnitAddCircle) = e₀ (p ⟨0, hm⟩) := AddCircle.coe_equivIco
  let e₁ := unitAddCirclePuncturedIoo a
  have hne0 : ∀ j : Fin (m - 1), e₀ (p ⟨j.1 + 1, by omega⟩) ≠ (a : UnitAddCircle) := by
    intro j hj
    have hidx := congrArg Fin.val (hp (e₀.injective (hj.trans ha)))
    dsimp at hidx; omega
  let c : Fin (m - 1) → ℝ := fun j ↦ (e₁ ⟨e₀ (p ⟨j.1 + 1, by omega⟩), hne0 j⟩ : ℝ)
  have hc_mem : ∀ j, c j ∈ Set.Ioo a (a + 1) :=
    fun j ↦ (e₁ ⟨e₀ (p ⟨j.1 + 1, by omega⟩), hne0 j⟩).2
  have hc_inj : Function.Injective c := by
    intro j₁ j₂ h
    have hidx := congrArg Fin.val
      (hp (e₀.injective (congrArg Subtype.val (e₁.injective (Subtype.ext h)))))
    dsimp at hidx; ext; omega
  let S : Finset ℝ := Finset.univ.image c
  have hS_card : S.card = m - 1 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
  let pt : Fin (m - 1) ↪o ℝ := S.orderEmbOfFin hS_card
  have hpt_mem : ∀ k : Fin (m - 1), pt k ∈ S := fun k ↦ S.orderEmbOfFin_mem hS_card k
  have hpt_Ioo : ∀ k : Fin (m - 1), pt k ∈ Set.Ioo a (a + 1) := fun k ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hpt_mem k)
    simpa [← hj] using hc_mem j
  let cuts : Fin (m + 1) → ℝ := fun i ↦
    if h0 : i.1 = 0 then a
    else if hm1 : i.1 = m then a + 1
    else pt ⟨i.1 - 1, by have := i.isLt; omega⟩
  have hcuts0 : cuts 0 = a := by
    dsimp only [cuts]
    simp only [Fin.val_zero, ↓reduceDIte]
  have hcutsm : cuts (Fin.last m) = a + 1 := by
    have hne : m ≠ 0 := by omega
    dsimp only [cuts]
    simp only [Fin.val_last, hne, ↓reduceDIte]
  have hcuts_strict : StrictMono cuts := by
    intro i₁ i₂ hlt
    have hi₁m : i₁.1 < m := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₂.2)
    have hi₂0 : i₂.1 ≠ 0 := by omega
    have hm0 : m ≠ 0 := by omega
    by_cases h1 : i₁.1 = 0
    · have hc1 : cuts i₁ = a := by dsimp only [cuts]; simp only [h1, ↓reduceDIte]
      rw [hc1]
      by_cases h2 : i₂.1 = m
      · have hc2 : cuts i₂ = a + 1 := by dsimp only [cuts]; simp only [h2, hm0, ↓reduceDIte]
        rw [hc2]; linarith
      · have hc2 : cuts i₂ = pt ⟨i₂.1 - 1, by have := i₂.isLt; omega⟩ := by
          dsimp only [cuts]; simp only [hi₂0, h2, ↓reduceDIte]
        rw [hc2]; exact (hpt_Ioo _).1
    · have hc1 : cuts i₁ = pt ⟨i₁.1 - 1, by omega⟩ := by
        dsimp only [cuts]; simp only [h1, hi₁m.ne, ↓reduceDIte]
      rw [hc1]
      by_cases h2 : i₂.1 = m
      · have hc2 : cuts i₂ = a + 1 := by dsimp only [cuts]; simp only [h2, hm0, ↓reduceDIte]
        rw [hc2]; exact (hpt_Ioo _).2
      · have hc2 : cuts i₂ = pt ⟨i₂.1 - 1, by have := i₂.isLt; omega⟩ := by
          dsimp only [cuts]; simp only [hi₂0, h2, ↓reduceDIte]
        rw [hc2]
        exact pt.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hcuts_mid : ∀ k : Fin (m - 1), cuts ⟨k.1 + 1, by omega⟩ = pt k := by
    intro k
    have h0 : k.1 + 1 ≠ 0 := by omega
    have hm' : k.1 + 1 ≠ m := by omega
    dsimp only [cuts]; simp only [h0, hm', ↓reduceDIte]
    exact congrArg pt (Fin.ext (Nat.add_sub_cancel k.1 1))
  have hpt_coe : ∀ k : Fin (m - 1), ∃ l : Fin m, l.1 ≠ 0 ∧ (pt k : UnitAddCircle) = e₀ (p l) := by
    intro k
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hpt_mem k)
    refine ⟨⟨j.1 + 1, by have := j.isLt; omega⟩, by dsimp; omega, ?_⟩
    have hsub := congrArg Subtype.val
      (e₁.symm_apply_apply ⟨e₀ (p ⟨j.1 + 1, by omega⟩), hne0 j⟩)
    rw [unitAddCirclePuncturedIoo_symm_coe] at hsub
    simpa [c, hj] using hsub
  have hpt_surj : ∀ j : Fin (m - 1), ∃ k : Fin (m - 1), pt k = c j := by
    intro j
    have hcS : c j ∈ (S : Set ℝ) := Finset.mem_image_of_mem c (Finset.mem_univ j)
    rw [← Finset.range_orderEmbOfFin S hS_card] at hcS
    exact hcS
  exact
    { a := a
      ha := ha
      hne0 := hne0
      c := c
      hc_def := fun _ ↦ rfl
      pt := pt
      cuts := cuts
      cuts0 := hcuts0
      cutsm := hcutsm
      cuts_strict := hcuts_strict
      cuts_mid_eq := hcuts_mid
      pt_coe := hpt_coe
      pt_surj := hpt_surj }

private noncomputable def buildComplHomeo {m : ℕ} {hm : 1 ≤ m} {p : Fin m → TopCat.sphere.{0} 1}
    {hp : Function.Injective p} (C : CutProfile hm p hp) :
    ↥((Set.range p)ᶜ) ≃ₜ Fin m × Set.Ioo (0 : ℝ) 1 := by
  let e₀ := sphereOneHomeomorphUnitAddCircle
  let e₁ := unitAddCirclePuncturedIoo C.a
  have hne_a : ∀ z : ↥((Set.range p)ᶜ), e₀ z.1 ≠ (C.a : UnitAddCircle) := fun z h ↦
    z.2 ⟨⟨0, hm⟩, e₀.injective (h.trans C.ha).symm⟩
  let xReal : ↥((Set.range p)ᶜ) → ℝ := fun z ↦ (e₁ ⟨e₀ z.1, hne_a z⟩ : ℝ)
  have hx_cont : Continuous xReal :=
    continuous_subtype_val.comp (e₁.continuous.comp
      ((e₀.continuous.comp continuous_subtype_val).subtype_mk _))
  have hx_bounds : ∀ z : ↥((Set.range p)ᶜ), C.cuts 0 < xReal z ∧
      xReal z < C.cuts (Fin.last m) ∧ ∀ k : Fin (m + 1), xReal z ≠ C.cuts k := by
    intro z
    have hIoo := (e₁ ⟨e₀ z.1, hne_a z⟩).2
    refine ⟨C.cuts0.symm ▸ hIoo.1, C.cutsm.symm ▸ hIoo.2, fun k hkx ↦ ?_⟩
    by_cases h0 : k.1 = 0
    · have hk0 : k = 0 := Fin.ext h0
      rw [hk0, C.cuts0] at hkx; linarith [hIoo.1]
    · by_cases hm_eq : k.1 = m
      · have hkm : k = Fin.last m := Fin.ext hm_eq
        rw [hkm, C.cutsm] at hkx; linarith [hIoo.2]
      · let k' : Fin (m - 1) := ⟨k.1 - 1, by omega⟩
        have hkeq : k = ⟨k'.1 + 1, by omega⟩ := Fin.ext (by simp [k']; omega)
        have hcut : C.cuts k = C.pt k' := by simpa [← hkeq] using C.cuts_mid_eq k'
        obtain ⟨l, _, hl⟩ := C.pt_coe k'
        have he₁ := congrArg Subtype.val (e₁.symm_apply_apply ⟨e₀ z.1, hne_a z⟩)
        rw [unitAddCirclePuncturedIoo_symm_coe] at he₁
        have hz_eq : e₀ z.1 = e₀ (p l) := by
          change (xReal z : UnitAddCircle) = e₀ z.1 at he₁
          rw [← he₁, hkx, hcut, hl]
        exact z.2 ⟨l, e₀.injective hz_eq.symm⟩
  let hex : ∀ z, ∃! j : Fin m, C.cuts j.castSucc < xReal z ∧ xReal z < C.cuts j.succ :=
    fun z ↦ exists_unique_fin_interval C.cuts_strict
      (hx_bounds z).1 (hx_bounds z).2.1 (hx_bounds z).2.2
  let idx : ↥((Set.range p)ᶜ) → Fin m := fun z ↦ (hex z).choose
  have hspec : ∀ z, C.cuts (idx z).castSucc < xReal z ∧ xReal z < C.cuts (idx z).succ :=
    fun z ↦ (hex z).choose_spec.1
  have huniq : ∀ z (j : Fin m), C.cuts j.castSucc < xReal z → xReal z < C.cuts j.succ →
      idx z = j := fun z j h1 h2 ↦ (hex z).unique (hspec z) ⟨h1, h2⟩
  let toFunCompl : ↥((Set.range p)ᶜ) → Fin m × Set.Ioo (0 : ℝ) 1 := fun z ↦
    let j := idx z
    let d := C.cuts j.succ - C.cuts j.castSucc
    have hd : 0 < d := sub_pos.mpr (C.cuts_strict Fin.castSucc_lt_succ)
    (j, ⟨(xReal z - C.cuts j.castSucc) / d,
      ⟨div_pos (sub_pos.mpr (hspec z).1) hd, (div_lt_one hd).mpr (by linarith [(hspec z).2])⟩⟩)
  have hto_cont : Continuous toFunCompl := by
    rw [continuous_iff_continuousAt]
    intro z₀
    let j₀ := idx z₀
    let d₀ := C.cuts j₀.succ - C.cuts j₀.castSucc
    have hd₀ : 0 < d₀ := sub_pos.mpr (C.cuts_strict Fin.castSucc_lt_succ)
    let U₀ : Set ↥((Set.range p)ᶜ) := {z | C.cuts j₀.castSucc < xReal z ∧ xReal z < C.cuts j₀.succ}
    have hU₀ : U₀ ∈ nhds z₀ := (isOpen_Ioo.preimage hx_cont).mem_nhds (hspec z₀)
    let g₀ : U₀ → Fin m × Set.Ioo (0 : ℝ) 1 := fun u ↦
      (j₀, ⟨(xReal u.1 - C.cuts j₀.castSucc) / d₀,
        ⟨div_pos (sub_pos.mpr u.2.1) hd₀, (div_lt_one hd₀).mpr (by linarith [u.2.2])⟩⟩)
    have hg₀ : Continuous g₀ :=
      continuous_const.prodMk
        ((((hx_cont.comp continuous_subtype_val).sub continuous_const).div_const d₀).subtype_mk _)
    have hcon : ContinuousOn toFunCompl U₀ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg₀.congr fun u ↦ ?_
      have hj : idx u.1 = j₀ := huniq u.1 j₀ u.2.1 u.2.2
      have hval : ((g₀ u).2 : ℝ) = ((toFunCompl u.1).2 : ℝ) := by
        dsimp only [g₀, toFunCompl, d₀]
        rw [hj]
      exact Prod.ext hj.symm (Subtype.ext hval)
    exact hcon.continuousAt hU₀
  have hmem_Ioo : ∀ (j : Fin m) (t : Set.Ioo (0 : ℝ) 1),
      C.cuts j.castSucc + t.1 * (C.cuts j.succ - C.cuts j.castSucc) ∈ Set.Ioo C.a (C.a + 1) := by
    intro j t
    have hd : 0 < C.cuts j.succ - C.cuts j.castSucc :=
      sub_pos.mpr (C.cuts_strict Fin.castSucc_lt_succ)
    have h1 : C.cuts j.castSucc <
        C.cuts j.castSucc + t.1 * (C.cuts j.succ - C.cuts j.castSucc) := by
      linarith [mul_pos t.2.1 hd]
    have h2 : C.cuts j.castSucc + t.1 * (C.cuts j.succ - C.cuts j.castSucc) < C.cuts j.succ := by
      have hmul : t.1 * (C.cuts j.succ - C.cuts j.castSucc) <
          1 * (C.cuts j.succ - C.cuts j.castSucc) :=
        mul_lt_mul_of_pos_right t.2.2 hd
      linarith
    have h0le : C.a ≤ C.cuts j.castSucc := C.cuts0 ▸ C.cuts_strict.monotone (Fin.zero_le _)
    have hle1 : C.cuts j.succ ≤ C.a + 1 := C.cutsm ▸ C.cuts_strict.monotone (Fin.le_last _)
    exact ⟨lt_of_le_of_lt h0le h1, lt_of_lt_of_le h2 hle1⟩
  have hinv_not_mem : ∀ (j : Fin m) (t : Set.Ioo (0 : ℝ) 1),
      e₀.symm (e₁.symm ⟨C.cuts j.castSucc + t.1 * (C.cuts j.succ - C.cuts j.castSucc),
        hmem_Ioo j t⟩).1 ∉ Set.range p := by
    intro j t ⟨l, hl⟩
    let y := C.cuts j.castSucc + t.1 * (C.cuts j.succ - C.cuts j.castSucc)
    have hd : 0 < C.cuts j.succ - C.cuts j.castSucc :=
      sub_pos.mpr (C.cuts_strict Fin.castSucc_lt_succ)
    have hy1 : C.cuts j.castSucc < y := by linarith [mul_pos t.2.1 hd]
    have hy2 : y < C.cuts j.succ := by
      have : t.1 * (C.cuts j.succ - C.cuts j.castSucc) < 1 * (C.cuts j.succ - C.cuts j.castSucc) :=
        mul_lt_mul_of_pos_right t.2.2 hd
      linarith
    by_cases hl0 : l.1 = 0
    · have hl_eq : l = ⟨0, hm⟩ := Fin.ext hl0
      rw [hl_eq] at hl
      have heq := congrArg e₀ hl
      rw [e₀.apply_symm_apply] at heq
      exact (e₁.symm ⟨y, hmem_Ioo j t⟩).2 (heq.symm.trans C.ha.symm)
    · obtain ⟨k, hk⟩ := C.pt_surj ⟨l.1 - 1, by omega⟩
      have hl_eq : (⟨(l.1 - 1) + 1, by omega⟩ : Fin m) = l := Fin.ext (by dsimp; omega)
      have heq := congrArg e₀ hl
      rw [e₀.apply_symm_apply] at heq
      have hsub : e₁.symm ⟨y, hmem_Ioo j t⟩ =
          ⟨e₀ (p ⟨(l.1 - 1) + 1, by omega⟩), C.hne0 ⟨l.1 - 1, by omega⟩⟩ := by
        apply Subtype.ext; exact heq.symm.trans (congrArg (fun x ↦ e₀ (p x)) hl_eq.symm)
      have he₁ := congrArg (fun u ↦ (e₁ u : ℝ)) hsub
      rw [e₁.apply_symm_apply] at he₁
      have hy_eq : y = C.cuts ⟨k.1 + 1, by omega⟩ := by
        rw [C.cuts_mid_eq k, hk, C.hc_def ⟨l.1 - 1, by omega⟩]; exact he₁
      rw [hy_eq] at hy1 hy2
      rcases le_or_gt (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) j.castSucc with hle | hgt
      · linarith [C.cuts_strict.monotone hle]
      · have hle' : j.succ ≤ ⟨k.1 + 1, by omega⟩ :=
          Fin.le_def.mpr (by change j.1 + 1 ≤ k.1 + 1; have := Fin.lt_def.mp hgt; dsimp at *; omega)
        linarith [C.cuts_strict.monotone hle']
  let invFunCompl : Fin m × Set.Ioo (0 : ℝ) 1 → ↥((Set.range p)ᶜ) := fun q ↦
    ⟨e₀.symm (e₁.symm ⟨C.cuts q.1.castSucc + q.2.1 * (C.cuts q.1.succ - C.cuts q.1.castSucc),
      hmem_Ioo q.1 q.2⟩).1, hinv_not_mem q.1 q.2⟩
  have hinv_cont : Continuous invFunCompl := by
    refine continuous_of_discrete_fst (f := fun j t ↦ invFunCompl (j, t)) fun j ↦ ?_
    refine Continuous.subtype_mk ?_ _
    have hinner : Continuous (fun t : Set.Ioo (0 : ℝ) 1 ↦
        (⟨C.cuts j.castSucc + t.1 * (C.cuts j.succ - C.cuts j.castSucc),
          hmem_Ioo j t⟩ : Set.Ioo C.a (C.a + 1))) :=
      (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
    exact e₀.symm.continuous.comp (continuous_subtype_val.comp (e₁.symm.continuous.comp hinner))
  exact
    { toFun := toFunCompl
      invFun := invFunCompl
      left_inv := fun z ↦ by
        apply Subtype.ext
        have hval : C.cuts (idx z).castSucc + ((xReal z - C.cuts (idx z).castSucc) /
            (C.cuts (idx z).succ - C.cuts (idx z).castSucc)) *
              (C.cuts (idx z).succ - C.cuts (idx z).castSucc) = xReal z := by
          have hd : C.cuts (idx z).succ - C.cuts (idx z).castSucc ≠ 0 :=
            sub_ne_zero.mpr (C.cuts_strict Fin.castSucc_lt_succ).ne'
          field_simp [hd]; ring
        have hsub_pt : (⟨C.cuts (toFunCompl z).1.castSucc +
            (toFunCompl z).2.1 * (C.cuts (toFunCompl z).1.succ - C.cuts (toFunCompl z).1.castSucc),
            hmem_Ioo (toFunCompl z).1 (toFunCompl z).2⟩ : Set.Ioo C.a (C.a + 1)) =
            e₁ ⟨e₀ z.1, hne_a z⟩ := Subtype.ext hval
        dsimp only [invFunCompl]
        rw [hsub_pt, e₁.symm_apply_apply]
        exact e₀.symm_apply_apply z.1
      right_inv := fun ⟨j, t⟩ ↦ by
        let y := C.cuts j.castSucc + t.1 * (C.cuts j.succ - C.cuts j.castSucc)
        have hd : 0 < C.cuts j.succ - C.cuts j.castSucc :=
          sub_pos.mpr (C.cuts_strict Fin.castSucc_lt_succ)
        have hy1 : C.cuts j.castSucc < y := by linarith [mul_pos t.2.1 hd]
        have hy2 : y < C.cuts j.succ := by
          have : t.1 * (C.cuts j.succ - C.cuts j.castSucc) <
              1 * (C.cuts j.succ - C.cuts j.castSucc) :=
            mul_lt_mul_of_pos_right t.2.2 hd
          linarith
        have hx_eq : xReal (invFunCompl (j, t)) = y := by
          dsimp [xReal, invFunCompl]
          have hsub : (⟨e₀ (e₀.symm (e₁.symm ⟨y, hmem_Ioo j t⟩).1),
              hne_a (invFunCompl (j, t))⟩ :
              {z : UnitAddCircle // z ≠ (C.a : UnitAddCircle)}) =
              e₁.symm ⟨y, hmem_Ioo j t⟩ := Subtype.ext (e₀.apply_symm_apply _)
          rw [hsub, e₁.apply_symm_apply]
        have hj : idx (invFunCompl (j, t)) = j :=
          huniq _ j (hx_eq ▸ hy1) (hx_eq ▸ hy2)
        refine Prod.ext hj (Subtype.ext ?_)
        simp only [toFunCompl, hj, hx_eq, y]
        field_simp [hd.ne']; ring
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont }

private structure MidData {m : ℕ} {hm : 1 ≤ m} {p : Fin m → TopCat.sphere.{0} 1}
    {hp : Function.Injective p} (C : CutProfile hm p hp) where
  midVal : Fin m → ℝ
  midVal_bounds : ∀ j, C.cuts j.castSucc < midVal j ∧ midVal j < C.cuts j.succ
  midVal_Ioo : ∀ j, midVal j ∈ Set.Ioo C.a (C.a + 1)
  midVal_strict : StrictMono midVal
  mid : Fin m → TopCat.sphere.{0} 1
  mid_inj : Function.Injective mid
  mid_disjoint : Disjoint (Set.range p) (Set.range mid)
  mid_coe : ∀ j : Fin m, (midVal j : UnitAddCircle) = sphereOneHomeomorphUnitAddCircle (mid j)
  b : ℝ
  hb_def : b = midVal ⟨0, hm⟩
  hb_coe : (b : UnitAddCircle) = sphereOneHomeomorphUnitAddCircle (mid ⟨0, hm⟩)
  walls : Fin (m + 1) → ℝ
  targets : Fin m → ℝ
  walls0 : walls 0 = b
  walls_last : walls (Fin.last m) = b + 1
  walls_strict : StrictMono walls
  walls_lt_m : ∀ (k : Fin (m + 1)) (hk : k.1 < m), walls k = midVal ⟨k.1, hk⟩
  walls_castSucc : ∀ j : Fin m, walls j.castSucc = midVal j
  wt_lt : ∀ j, walls j.castSucc < targets j ∧ targets j < walls j.succ
  targets_Ioo : ∀ j, targets j ∈ Set.Ioo b (b + 1)
  targets_coe : ∀ j,
    sphereOneHomeomorphUnitAddCircle.symm (targets j : UnitAddCircle) ∈ Set.range p
  target_of_mem : ∀ z ∈ Set.range p,
    ∃ j : Fin m, (targets j : UnitAddCircle) = sphereOneHomeomorphUnitAddCircle z

private noncomputable def buildMidData {m : ℕ} {hm : 1 ≤ m} {p : Fin m → TopCat.sphere.{0} 1}
    {hp : Function.Injective p} (C : CutProfile hm p hp) : MidData C := by
  let e₀ := sphereOneHomeomorphUnitAddCircle
  let e₁ := unitAddCirclePuncturedIoo C.a
  let midVal : Fin m → ℝ := fun j ↦ (C.cuts j.castSucc + C.cuts j.succ) / 2
  have hbounds : ∀ j, C.cuts j.castSucc < midVal j ∧ midVal j < C.cuts j.succ := fun j ↦ by
    have hlt := C.cuts_strict (Fin.castSucc_lt_succ : j.castSucc < j.succ)
    dsimp only [midVal]
    constructor <;> linarith
  have hIoo : ∀ j, midVal j ∈ Set.Ioo C.a (C.a + 1) := fun j ↦
    ⟨lt_of_le_of_lt (C.cuts0 ▸ C.cuts_strict.monotone (Fin.zero_le _)) (hbounds j).1,
      lt_of_lt_of_le (hbounds j).2 (C.cutsm ▸ C.cuts_strict.monotone (Fin.le_last _))⟩
  have hstrict : StrictMono midVal := fun j₁ j₂ hlt ↦ by
    have hle := C.cuts_strict.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [(hbounds j₁).2, (hbounds j₂).1]
  let mid : Fin m → TopCat.sphere.{0} 1 := fun j ↦ e₀.symm (e₁.symm ⟨midVal j, hIoo j⟩).1
  have hmid_inj : Function.Injective mid := fun j₁ j₂ heq ↦ by
    have h1 := congrArg e₀ heq
    rw [e₀.apply_symm_apply, e₀.apply_symm_apply] at h1
    have h2 := congrArg (fun u ↦ (e₁ u : ℝ)) (Subtype.ext h1)
    rw [e₁.apply_symm_apply, e₁.apply_symm_apply] at h2
    exact hstrict.injective h2
  have hmid_coe : ∀ j, (midVal j : UnitAddCircle) = e₀ (mid j) := fun j ↦ by
    dsimp [mid]
    rw [e₀.apply_symm_apply, unitAddCirclePuncturedIoo_symm_coe]
  have hdisj : Disjoint (Set.range p) (Set.range mid) := by
    rw [Set.disjoint_left]
    rintro z ⟨l, rfl⟩ ⟨j, hj⟩
    by_cases hl0 : l.1 = 0
    · have hl_eq : l = ⟨0, hm⟩ := Fin.ext hl0
      rw [hl_eq] at hj
      have heq := congrArg e₀ hj.symm
      rw [e₀.apply_symm_apply] at heq
      exact (e₁.symm ⟨midVal j, hIoo j⟩).2 (heq.symm.trans C.ha.symm)
    · obtain ⟨k, hk⟩ := C.pt_surj ⟨l.1 - 1, by omega⟩
      have hl_eq : (⟨(l.1 - 1) + 1, by omega⟩ : Fin m) = l := Fin.ext (by dsimp; omega)
      have heq := congrArg e₀ hj.symm
      rw [e₀.apply_symm_apply] at heq
      have hsub : e₁.symm ⟨midVal j, hIoo j⟩ =
          ⟨e₀ (p ⟨(l.1 - 1) + 1, by omega⟩), C.hne0 ⟨l.1 - 1, by omega⟩⟩ := by
        apply Subtype.ext; exact heq.symm.trans (congrArg (fun x ↦ e₀ (p x)) hl_eq.symm)
      have he₁ := congrArg (fun u ↦ (e₁ u : ℝ)) hsub
      rw [e₁.apply_symm_apply] at he₁
      have hmid_eq : midVal j = C.cuts ⟨k.1 + 1, by omega⟩ := by
        rw [C.cuts_mid_eq k, hk, C.hc_def ⟨l.1 - 1, by omega⟩]; exact he₁
      have hbj := hbounds j
      rw [hmid_eq] at hbj
      rcases le_or_gt (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) j.castSucc with hle | hgt
      · linarith [hbj.1, C.cuts_strict.monotone hle]
      · have hle' : j.succ ≤ ⟨k.1 + 1, by omega⟩ :=
          Fin.le_def.mpr (by change j.1 + 1 ≤ k.1 + 1; have := Fin.lt_def.mp hgt; dsimp at *; omega)
        linarith [hbj.2, C.cuts_strict.monotone hle']
  let b := midVal ⟨0, hm⟩
  have hb_coe : (b : UnitAddCircle) = e₀ (mid ⟨0, hm⟩) := hmid_coe ⟨0, hm⟩
  let walls : Fin (m + 1) → ℝ := fun i ↦ if h : i.1 < m then midVal ⟨i.1, h⟩ else b + 1
  let targets : Fin m → ℝ := fun j ↦ C.cuts j.succ
  have h0m : (0 : Fin (m + 1)).1 < m := hm
  have hwalls0 : walls 0 = b := by
    dsimp only [walls]
    split_ifs
    exact congrArg midVal (Fin.ext rfl)
  have hwalls_last : walls (Fin.last m) = b + 1 := by simp [walls]
  have hwalls_lt_m : ∀ (k : Fin (m + 1)) (hk : k.1 < m), walls k = midVal ⟨k.1, hk⟩ := fun k hk ↦ by
    simp only [walls, hk, ↓reduceDIte]
  have hwalls_castSucc : ∀ j : Fin m, walls j.castSucc = midVal j := fun j ↦ by
    simp only [walls, Fin.val_castSucc, j.2, ↓reduceDIte, Fin.eta]
  have hw_strict : StrictMono walls := fun i₁ i₂ hlt ↦ by
    have hi₁m : i₁.1 < m := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₂.2)
    by_cases hi₂m : i₂.1 < m
    · simp only [walls, hi₁m, ↓reduceDIte, hi₂m]; exact hstrict (Fin.mk_lt_mk.mpr hlt)
    · simp only [walls, hi₁m, ↓reduceDIte, hi₂m]
      have h1 : midVal ⟨i₁.1, hi₁m⟩ < C.a + 1 := (hIoo _).2
      have h2 : C.a < b := by simpa [b, C.cuts0] using (hbounds ⟨0, hm⟩).1
      linarith
  have hwt : ∀ j : Fin m, walls j.castSucc < targets j ∧ targets j < walls j.succ := fun j ↦ by
    rw [hwalls_castSucc j]
    refine ⟨(hbounds j).2, ?_⟩
    by_cases hj1 : j.1 + 1 < m
    · have hright : walls j.succ = midVal ⟨j.1 + 1, hj1⟩ := by
        simp only [walls, Fin.val_succ, hj1, ↓reduceDIte]
      rw [hright]; exact (hbounds ⟨j.1 + 1, hj1⟩).1
    · have hj_last : j.succ = Fin.last m := Fin.ext (by dsimp; omega)
      dsimp only [targets]
      rw [hj_last, hwalls_last, C.cutsm]
      have h2 : C.a < b := by simpa [b, C.cuts0] using (hbounds ⟨0, hm⟩).1
      linarith
  have ht_Ioo : ∀ j, targets j ∈ Set.Ioo b (b + 1) := fun j ↦
    ⟨lt_of_le_of_lt (hwalls0 ▸ hw_strict.monotone (Fin.zero_le _)) (hwt j).1,
      lt_of_lt_of_le (hwt j).2 (hwalls_last ▸ hw_strict.monotone (Fin.le_last _))⟩
  have ht_coe : ∀ j, e₀.symm (targets j : UnitAddCircle) ∈ Set.range p := fun j ↦ by
    by_cases hj1 : j.1 + 1 < m
    · obtain ⟨l, _, hl⟩ := C.pt_coe ⟨j.1, by omega⟩
      have htc : (targets j : UnitAddCircle) = e₀ (p l) := by
        have hsucc : j.succ = ⟨j.1 + 1, by omega⟩ := rfl
        dsimp only [targets]
        rw [hsucc, C.cuts_mid_eq ⟨j.1, by omega⟩]; exact hl
      exact ⟨l, by rw [htc, e₀.symm_apply_apply]⟩
    · have hj_last : j.succ = Fin.last m := Fin.ext (by dsimp; omega)
      refine ⟨⟨0, hm⟩, ?_⟩
      have htc : (targets j : UnitAddCircle) = e₀ (p ⟨0, hm⟩) := by
        dsimp only [targets]
        rw [hj_last, C.cutsm, AddCircle.coe_add_period, C.ha]
      rw [htc, e₀.symm_apply_apply]
  have htarget_of : ∀ z ∈ Set.range p, ∃ j : Fin m, (targets j : UnitAddCircle) = e₀ z := by
    rintro z ⟨l, rfl⟩
    by_cases hl0 : l.1 = 0
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      have hlast : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by dsimp; omega)
      have hl_eq : l = ⟨0, hm⟩ := Fin.ext hl0
      dsimp only [targets]
      rw [hlast, C.cutsm, AddCircle.coe_add_period, C.ha, hl_eq]
    · obtain ⟨k, hk⟩ := C.pt_surj ⟨l.1 - 1, by omega⟩
      have hl_eq : (⟨(l.1 - 1) + 1, by omega⟩ : Fin m) = l := Fin.ext (by dsimp; omega)
      refine ⟨⟨k.1, k.2.trans_le (Nat.sub_le m 1)⟩, ?_⟩
      have he₁ := congrArg Subtype.val
        (e₁.symm_apply_apply ⟨e₀ (p ⟨(l.1 - 1) + 1, by omega⟩), C.hne0 ⟨l.1 - 1, by omega⟩⟩)
      rw [unitAddCirclePuncturedIoo_symm_coe] at he₁
      have hcut : targets ⟨k.1, k.2.trans_le (Nat.sub_le m 1)⟩ = C.pt k := by
        dsimp only [targets]
        exact C.cuts_mid_eq k
      rw [hcut, hk, C.hc_def ⟨l.1 - 1, by omega⟩]
      exact he₁.trans (congrArg (fun x ↦ e₀ (p x)) hl_eq)
  exact
    { midVal := midVal
      midVal_bounds := hbounds
      midVal_Ioo := hIoo
      midVal_strict := hstrict
      mid := mid
      mid_inj := hmid_inj
      mid_disjoint := hdisj
      mid_coe := hmid_coe
      b := b
      hb_def := rfl
      hb_coe := hb_coe
      walls := walls
      targets := targets
      walls0 := hwalls0
      walls_last := hwalls_last
      walls_strict := hw_strict
      walls_lt_m := hwalls_lt_m
      walls_castSucc := hwalls_castSucc
      wt_lt := hwt
      targets_Ioo := ht_Ioo
      targets_coe := ht_coe
      target_of_mem := htarget_of }

private noncomputable def buildMidRetract {m : ℕ} {hm : 1 ≤ m} {p : Fin m → TopCat.sphere.{0} 1}
    {hp : Function.Injective p} {C : CutProfile hm p hp} (M : MidData C) :
    {H : C(unitInterval × ↥((Set.range M.mid)ᶜ), ↥((Set.range M.mid)ᶜ)) //
      (∀ z, H (0, z) = z) ∧ (∀ z, (H (1, z)).1 ∈ Set.range p) ∧
        (∀ z, z.1 ∈ Set.range p → ∀ t, H (t, z) = z)} := by
  let e₀ := sphereOneHomeomorphUnitAddCircle
  let e₂ := unitAddCirclePuncturedIoo M.b
  have hne_b : ∀ z : ↥((Set.range M.mid)ᶜ), e₀ z.1 ≠ (M.b : UnitAddCircle) := fun z h ↦
    z.2 ⟨⟨0, hm⟩, e₀.injective (h.trans M.hb_coe).symm⟩
  let yReal : ↥((Set.range M.mid)ᶜ) → ℝ := fun z ↦ (e₂ ⟨e₀ z.1, hne_b z⟩ : ℝ)
  have hy_cont : Continuous yReal :=
    continuous_subtype_val.comp (e₂.continuous.comp
      ((e₀.continuous.comp continuous_subtype_val).subtype_mk _))
  have hy_bounds : ∀ z : ↥((Set.range M.mid)ᶜ),
      M.walls 0 < yReal z ∧ yReal z < M.walls (Fin.last m) ∧
        ∀ k : Fin (m + 1), yReal z ≠ M.walls k := by
    intro z
    have hIoo := (e₂ ⟨e₀ z.1, hne_b z⟩).2
    refine ⟨M.walls0.symm ▸ hIoo.1, M.walls_last.symm ▸ hIoo.2, fun k hky ↦ ?_⟩
    by_cases hk_lt : k.1 < m
    · have hwall : M.walls k = M.midVal ⟨k.1, hk_lt⟩ := M.walls_lt_m k hk_lt
      have hmid_coe : ((M.midVal ⟨k.1, hk_lt⟩ : ℝ) : UnitAddCircle) = e₀ (M.mid ⟨k.1, hk_lt⟩) :=
        M.mid_coe ⟨k.1, hk_lt⟩
      have he₂ := congrArg Subtype.val (e₂.symm_apply_apply ⟨e₀ z.1, hne_b z⟩)
      rw [unitAddCirclePuncturedIoo_symm_coe] at he₂
      have hz_eq : e₀ z.1 = e₀ (M.mid ⟨k.1, hk_lt⟩) := by
        change (yReal z : UnitAddCircle) = e₀ z.1 at he₂
        rw [← he₂, hky, hwall, hmid_coe]
      exact z.2 ⟨⟨k.1, hk_lt⟩, e₀.injective hz_eq.symm⟩
    · have hkl : k = Fin.last m := Fin.ext (by have := k.isLt; dsimp; omega)
      rw [hkl, M.walls_last] at hky; linarith [hIoo.2]
  let hex : ∀ z, ∃! j : Fin m, M.walls j.castSucc < yReal z ∧ yReal z < M.walls j.succ :=
    fun z ↦ exists_unique_fin_interval M.walls_strict
      (hy_bounds z).1 (hy_bounds z).2.1 (hy_bounds z).2.2
  let wIdx : ↥((Set.range M.mid)ᶜ) → Fin m := fun z ↦ (hex z).choose
  have hw_spec : ∀ z, M.walls (wIdx z).castSucc < yReal z ∧ yReal z < M.walls (wIdx z).succ :=
    fun z ↦ (hex z).choose_spec.1
  have hw_uniq : ∀ z (j : Fin m), M.walls j.castSucc < yReal z → yReal z < M.walls j.succ →
      wIdx z = j := fun z j h1 h2 ↦ (hex z).unique (hw_spec z) ⟨h1, h2⟩
  let phi : unitInterval × ↥((Set.range M.mid)ᶜ) → ℝ := fun q ↦
    (1 - (q.1 : ℝ)) * yReal q.2 + (q.1 : ℝ) * M.targets (wIdx q.2)
  have hphi_bounds : ∀ q, M.walls (wIdx q.2).castSucc < phi q ∧ phi q < M.walls (wIdx q.2).succ :=
    fun q ↦ interval_convex_mem_Ioo (hw_spec q.2).1 (hw_spec q.2).2
      (M.wt_lt (wIdx q.2)).1 (M.wt_lt (wIdx q.2)).2 q.1
  have hphi_Ioo : ∀ q, phi q ∈ Set.Ioo M.b (M.b + 1) := fun q ↦
    ⟨lt_of_le_of_lt (M.walls0 ▸ M.walls_strict.monotone (Fin.zero_le _)) (hphi_bounds q).1,
      lt_of_lt_of_le (hphi_bounds q).2 (M.walls_last ▸ M.walls_strict.monotone (Fin.le_last _))⟩
  have hphi_not_mid : ∀ q, e₀.symm (e₂.symm ⟨phi q, hphi_Ioo q⟩).1 ∉ Set.range M.mid := by
    intro q ⟨k, hk⟩
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, hm⟩ := Fin.ext hk0
      rw [hk_eq] at hk
      have heq := congrArg e₀ hk; rw [e₀.apply_symm_apply] at heq
      exact (e₂.symm ⟨phi q, hphi_Ioo q⟩).2 (heq.symm.trans M.hb_coe.symm)
    · have hk_mem : M.midVal k ∈ Set.Ioo M.b (M.b + 1) := by
        refine ⟨M.hb_def ▸ M.midVal_strict (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hk0)), ?_⟩
        have h1 : M.midVal k < C.a + 1 := (M.midVal_Ioo k).2
        have h2 : C.a < M.b := by simpa [M.hb_def, C.cuts0] using (M.midVal_bounds ⟨0, hm⟩).1
        linarith
      have hmid_eq : (e₀ (M.mid k) : UnitAddCircle) = (e₂.symm ⟨M.midVal k, hk_mem⟩).1 := by
        rw [unitAddCirclePuncturedIoo_symm_coe, ← M.mid_coe k]
      have heq := congrArg e₀ hk; rw [e₀.apply_symm_apply, hmid_eq] at heq
      have he₂ := congrArg (fun u ↦ (e₂ u : ℝ)) (Subtype.ext heq)
      rw [e₂.apply_symm_apply, e₂.apply_symm_apply] at he₂
      have hw_eq : M.walls k.castSucc = M.midVal k := M.walls_castSucc k
      change M.midVal k = phi q at he₂
      rw [← hw_eq] at he₂
      rcases le_or_gt k (wIdx q.2) with hle | hgt
      · linarith [(hphi_bounds q).1, M.walls_strict.monotone (Fin.castSucc_le_castSucc_iff.mpr hle)]
      · linarith [(hphi_bounds q).2, M.walls_strict.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]
  let retractFun : unitInterval × ↥((Set.range M.mid)ᶜ) → ↥((Set.range M.mid)ᶜ) := fun q ↦
    ⟨e₀.symm (e₂.symm ⟨phi q, hphi_Ioo q⟩).1, hphi_not_mid q⟩
  have hret_cont : Continuous retractFun := by
    rw [continuous_iff_continuousAt]
    intro q₀
    let j₀ := wIdx q₀.2
    let U₀ : Set (unitInterval × ↥((Set.range M.mid)ᶜ)) :=
      {q | M.walls j₀.castSucc < yReal q.2 ∧ yReal q.2 < M.walls j₀.succ}
    have hU₀ : U₀ ∈ nhds q₀ :=
      (isOpen_Ioo.preimage (hy_cont.comp continuous_snd)).mem_nhds (hw_spec q₀.2)
    let y' : U₀ → Set.Ioo M.b (M.b + 1) := fun u ↦
      ⟨(1 - (u.1.1 : ℝ)) * yReal u.1.2 + (u.1.1 : ℝ) * M.targets j₀, by
        have hm1 := interval_convex_mem_Ioo u.2.1 u.2.2 (M.wt_lt j₀).1 (M.wt_lt j₀).2 u.1.1
        exact ⟨lt_of_le_of_lt (M.walls0 ▸ M.walls_strict.monotone (Fin.zero_le _)) hm1.1,
          lt_of_lt_of_le hm1.2 (M.walls_last ▸ M.walls_strict.monotone (Fin.le_last _))⟩⟩
    have hy'_cont : Continuous y' := by
      refine Continuous.subtype_mk ?_ _
      have ht : Continuous (fun u : U₀ ↦ (u.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hy : Continuous (fun u : U₀ ↦ yReal u.1.2) :=
        hy_cont.comp (continuous_snd.comp continuous_subtype_val)
      exact ((continuous_const.sub ht).mul hy).add (ht.mul continuous_const)
    let g₀ : U₀ → ↥((Set.range M.mid)ᶜ) := fun u ↦
      ⟨e₀.symm (e₂.symm (y' u)).1, by
        have hj : wIdx u.1.2 = j₀ := hw_uniq u.1.2 j₀ u.2.1 u.2.2
        have hsub : y' u = ⟨phi u.1, hphi_Ioo u.1⟩ :=
          Subtype.ext (by dsimp only [y', phi]; rw [hj])
        rw [hsub]; exact hphi_not_mid u.1⟩
    have hg₀ : Continuous g₀ :=
      (e₀.symm.continuous.comp (continuous_subtype_val.comp
        (e₂.symm.continuous.comp hy'_cont))).subtype_mk _
    have hcon : ContinuousOn retractFun U₀ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg₀.congr fun u ↦ ?_
      have hj : wIdx u.1.2 = j₀ := hw_uniq u.1.2 j₀ u.2.1 u.2.2
      have hsub : y' u = ⟨phi u.1, hphi_Ioo u.1⟩ :=
        Subtype.ext (by dsimp only [y', phi]; rw [hj])
      exact Subtype.ext
        (congrArg (fun x : Set.Ioo M.b (M.b + 1) ↦ e₀.symm (e₂.symm x).1) hsub)
    exact hcon.continuousAt hU₀
  refine ⟨⟨retractFun, hret_cont⟩, ?_, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    have hphi0 : phi (0, z) = yReal z := by simp [phi]
    have he₂ : e₂.symm ⟨phi (0, z), hphi_Ioo (0, z)⟩ = ⟨e₀ z.1, hne_b z⟩ := by
      apply e₂.injective; rw [e₂.apply_symm_apply]; exact Subtype.ext hphi0
    dsimp [retractFun]; rw [he₂]; exact e₀.symm_apply_apply z.1
  · intro z
    have hphi1 : phi (1, z) = M.targets (wIdx z) := by simp [phi]
    have hsub : (⟨phi (1, z), hphi_Ioo (1, z)⟩ : Set.Ioo M.b (M.b + 1)) =
        ⟨M.targets (wIdx z), M.targets_Ioo (wIdx z)⟩ := Subtype.ext hphi1
    have hcoe : (e₂.symm ⟨phi (1, z), hphi_Ioo (1, z)⟩).1 =
        (M.targets (wIdx z) : UnitAddCircle) :=
      (congrArg (fun x : Set.Ioo M.b (M.b + 1) ↦ (e₂.symm x).1) hsub).trans
        (unitAddCirclePuncturedIoo_symm_coe M.b ⟨M.targets (wIdx z), M.targets_Ioo (wIdx z)⟩)
    dsimp [retractFun]; rw [hcoe]; exact M.targets_coe (wIdx z)
  · intro z hz t
    obtain ⟨j', hj'⟩ := M.target_of_mem z.1 hz
    have hy_eq : yReal z = M.targets j' := by
      dsimp [yReal]
      have hsub : (⟨e₀ z.1, hne_b z⟩ : {u : UnitAddCircle // u ≠ (M.b : UnitAddCircle)}) =
          e₂.symm ⟨M.targets j', M.targets_Ioo j'⟩ := by
        apply Subtype.ext
        change e₀ z.1 = ((unitAddCirclePuncturedIoo M.b).symm _ : UnitAddCircle)
        rw [unitAddCirclePuncturedIoo_symm_coe, ← hj']
      rw [hsub, e₂.apply_symm_apply]
    have hj_eq : wIdx z = j' :=
      hw_uniq z j' (hy_eq ▸ (M.wt_lt j').1) (hy_eq ▸ (M.wt_lt j').2)
    have hphit : phi (t, z) = yReal z := by simp only [phi, hj_eq, ← hy_eq]; ring
    apply Subtype.ext
    have he₂ : e₂.symm ⟨phi (t, z), hphi_Ioo (t, z)⟩ = ⟨e₀ z.1, hne_b z⟩ := by
      apply e₂.injective; rw [e₂.apply_symm_apply]; exact Subtype.ext hphit
    dsimp [retractFun]; rw [he₂]; exact e₀.symm_apply_apply z.1

/-- For any injective family $p : \mathrm{Fin}\, m \to S^1$ ($m \ge 1$), the punctured circle
$S^1 \setminus \mathrm{range}(p)$ is homeomorphic to $\mathrm{Fin}\, m \times (0, 1)$. -/
noncomputable def sphereComplHomeomorph {m : ℕ} (hm : 1 ≤ m)
    (p : Fin m → TopCat.sphere.{0} 1) (hp : Function.Injective p) :
    ↥((Set.range p)ᶜ) ≃ₜ Fin m × Set.Ioo (0 : ℝ) 1 :=
  buildComplHomeo (buildCutProfile hm p hp)

/-! ### 2. Disjoint Torus Grids and Mayer–Vietoris Homology Calculation -/

/-- A disjoint grid of $n$ inner loops $S^1 \times \{q_i\}$ and $m$ outer loops $\{p_j\} \times S^1$
in $T^2 = S^1 \times S^1$. -/
def torus2Grid {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) : Set torus2 :=
  (⋃ i : Fin n, torus2InnerLoop (q i)) ∪ (⋃ j : Fin m, torus2OuterLoop (p j))

theorem torus2InnerLoop_subset_torus2Grid {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) (i : Fin n) : torus2InnerLoop (q i) ⊆ torus2Grid p q :=
  Set.subset_union_of_subset_left (Set.subset_iUnion (fun k ↦ torus2InnerLoop (q k)) i) _

theorem torus2OuterLoop_subset_torus2Grid {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) (j : Fin m) : torus2OuterLoop (p j) ⊆ torus2Grid p q :=
  Set.subset_union_of_subset_right (Set.subset_iUnion (fun k ↦ torus2OuterLoop (p k)) j) _

private def torus2PartialGrid {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) (k : ℕ) : Set torus2 :=
  {f | (∃ i : Fin n, i.1 < k ∧ f 1 = q i) ∨ f 0 ∈ Set.range p}

private theorem torus2PartialGrid_zero {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) :
    torus2PartialGrid p q 0 = {f : torus2 | ∃ j : Fin m, f 0 = p j} := by
  ext f; simp [torus2PartialGrid, Set.mem_range, eq_comm]

private theorem torus2PartialGrid_eq_grid {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) :
    torus2PartialGrid p q n = torus2Grid p q := by
  ext f
  simp only [torus2PartialGrid, torus2Grid, Set.mem_union, Set.mem_iUnion, Set.mem_range,
    Set.mem_ofPred_eq, Fin.is_lt, true_and]
  constructor <;> rintro (⟨i, hi⟩ | ⟨j, hj⟩)
  · exact Or.inl ⟨i, (mem_torus2InnerLoop_iff _ _).mpr hi⟩
  · exact Or.inr ⟨j, (mem_torus2OuterLoop_iff _ _).mpr hj.symm⟩
  · exact Or.inl ⟨i, (mem_torus2InnerLoop_iff _ _).mp hi⟩
  · exact Or.inr ⟨j, ((mem_torus2OuterLoop_iff _ _).mp hj).symm⟩

private theorem torus2PartialGrid_succ {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) {k : ℕ} (hk : k < n) :
    torus2PartialGrid p q (k + 1) =
      torus2PartialGrid p q k ∪ torus2InnerLoop (q ⟨k, hk⟩) := by
  ext f
  simp only [torus2PartialGrid, Set.mem_union, Set.mem_ofPred_eq]
  rw [mem_torus2InnerLoop_iff]
  constructor
  · rintro (⟨i, hi, hfq⟩ | hp)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact Or.inl (Or.inl ⟨i, hlt, hfq⟩)
      · exact Or.inr ((Fin.ext heq : i = ⟨k, hk⟩) ▸ hfq)
    · exact Or.inl (Or.inr hp)
  · rintro ((⟨i, hi, hfq⟩ | hp) | hfk)
    · exact Or.inl ⟨i, by omega, hfq⟩
    · exact Or.inr hp
    · exact Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hfk⟩

private theorem isClosed_torus2PartialGrid {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) (k : ℕ) :
    IsClosed (torus2PartialGrid p q k) := by
  have heq : torus2PartialGrid p q k =
      (⋃ i : Fin n, if i.1 < k then torus2InnerLoop (q i) else ∅) ∪
        (⋃ j : Fin m, torus2OuterLoop (p j)) := by
    ext f
    simp only [torus2PartialGrid, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro (⟨i, hi, hfq⟩ | ⟨j, hfp⟩)
      · refine Or.inl ⟨i, ?_⟩
        simp only [hi, ↓reduceIte]
        exact (mem_torus2InnerLoop_iff _ _).mpr hfq
      · exact Or.inr ⟨j, (mem_torus2OuterLoop_iff _ _).mpr hfp.symm⟩
    · rintro (⟨i, hi⟩ | ⟨j, hfp⟩)
      · by_cases hik : i.1 < k
        · simp only [hik, ↓reduceIte] at hi
          exact Or.inl ⟨i, hik, (mem_torus2InnerLoop_iff _ _).mp hi⟩
        · simp [hik] at hi
      · exact Or.inr ⟨j, ((mem_torus2OuterLoop_iff _ _).mp hfp).symm⟩
  rw [heq]
  refine IsClosed.union (isClosed_iUnion_of_finite fun i ↦ ?_)
    (isClosed_iUnion_of_finite fun j ↦ ?_)
  · split_ifs
    · exact isClosed_torus2InnerLoop _
    · exact isClosed_empty
  · exact isClosed_torus2OuterLoop _

private theorem pathConnectedSpace_torus2PartialGrid {m n : ℕ} (hm : 1 ≤ m)
    (p : Fin m → TopCat.sphere.{0} 1) (q : Fin n → TopCat.sphere.{0} 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    PathConnectedSpace (TopCat.of ↥(torus2PartialGrid p q k)) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  let pt₀ : torus2 := gridPair (p ⟨0, hm⟩) (q ⟨0, by omega⟩)
  refine ⟨pt₀, Or.inr ⟨⟨0, hm⟩, rfl⟩, fun f hf ↦ ?_⟩
  have hI : ∀ i : Fin n, i.1 < k → torus2InnerLoop (q i) ⊆ torus2PartialGrid p q k :=
    fun i hi _ hx ↦ Or.inl ⟨i, hi, (mem_torus2InnerLoop_iff _ _).mp hx⟩
  have hO : ∀ j : Fin m, torus2OuterLoop (p j) ⊆ torus2PartialGrid p q k :=
    fun j _ hx ↦ Or.inr ⟨j, ((mem_torus2OuterLoop_iff _ _).mp hx).symm⟩
  have hL₀ : IsPathConnected (torus2InnerLoop (q ⟨0, by omega⟩)) :=
    isPathConnected_iff_pathConnectedSpace.mpr (torus2InnerLoopHomeomorph _).symm.pathConnectedSpace
  have hM₀ : IsPathConnected (torus2OuterLoop (p ⟨0, hm⟩)) :=
    isPathConnected_iff_pathConnectedSpace.mpr (torus2OuterLoopHomeomorph _).symm.pathConnectedSpace
  rcases hf with ⟨i, hik, hfi⟩ | ⟨j, hfj⟩
  · have hLᵢ : IsPathConnected (torus2InnerLoop (q i)) :=
      isPathConnected_iff_pathConnectedSpace.mpr
        (torus2InnerLoopHomeomorph _).symm.pathConnectedSpace
    let midPt : torus2 := gridPair (p ⟨0, hm⟩) (q i)
    exact ((hM₀.joinedIn pt₀ ((mem_torus2OuterLoop_iff _ _).mpr rfl) midPt
        ((mem_torus2OuterLoop_iff _ _).mpr rfl)).mono (hO ⟨0, hm⟩)).trans
      ((hLᵢ.joinedIn midPt ((mem_torus2InnerLoop_iff _ _).mpr rfl) f
        ((mem_torus2InnerLoop_iff _ _).mpr hfi)).mono (hI i hik))
  · have hMⱼ : IsPathConnected (torus2OuterLoop (p j)) :=
      isPathConnected_iff_pathConnectedSpace.mpr
        (torus2OuterLoopHomeomorph _).symm.pathConnectedSpace
    let midPt : torus2 := gridPair (p j) (q ⟨0, by omega⟩)
    have h0lt : (⟨0, by omega⟩ : Fin n).1 < k := by dsimp; omega
    exact ((hL₀.joinedIn pt₀ ((mem_torus2InnerLoop_iff _ _).mpr rfl) midPt
        ((mem_torus2InnerLoop_iff _ _).mpr rfl)).mono (hI ⟨0, by omega⟩ h0lt)).trans
      ((hMⱼ.joinedIn midPt ((mem_torus2OuterLoop_iff _ _).mpr rfl) f
        ((mem_torus2OuterLoop_iff _ _).mpr hfj.symm)).mono (hO j))

private theorem torus2PartialGrid_zero_homology (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {m n : ℕ}
    (p : Fin m → TopCat.sphere.{0} 1) (hp : Function.Injective p)
    (q : Fin n → TopCat.sphere.{0} 1) :
    Module.Free R (subspaceHomology R (torus2PartialGrid p q 0) 0) ∧
      Module.Finite R (subspaceHomology R (torus2PartialGrid p q 0) 0) ∧
      Module.finrank R (subspaceHomology R (torus2PartialGrid p q 0) 0) = m ∧
      Module.Free R (subspaceHomology R (torus2PartialGrid p q 0) 1) ∧
      Module.Finite R (subspaceHomology R (torus2PartialGrid p q 0) 1) ∧
      Module.finrank R (subspaceHomology R (torus2PartialGrid p q 0) 1) = m ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (torus2PartialGrid p q 0) d)) := by
  let S : Finset (Fin m) → Set torus2 := fun s ↦ {f | ∃ j ∈ s, f 0 = p j}
  have hS_closed : ∀ s : Finset (Fin m), IsClosed (S s) := fun s ↦ by
    have heq : S s = ⋃ j : s, torus2OuterLoop (p j.1) := by
      ext f
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      refine ⟨fun ⟨j, hj, hfp⟩ ↦ ⟨j, hj, (mem_torus2OuterLoop_iff _ _).mpr hfp⟩, ?_⟩
      rintro ⟨j, hj, hfp⟩
      exact ⟨j, hj, (mem_torus2OuterLoop_iff _ _).mp hfp⟩
    rw [heq]; exact isClosed_iUnion_of_finite fun j ↦ isClosed_torus2OuterLoop (p j.1)
  have hS_hom : ∀ s : Finset (Fin m),
      Module.Free R (subspaceHomology R (S s) 0) ∧
        Module.Finite R (subspaceHomology R (S s) 0) ∧
        Module.finrank R (subspaceHomology R (S s) 0) = s.card ∧
        Module.Free R (subspaceHomology R (S s) 1) ∧
        Module.Finite R (subspaceHomology R (S s) 1) ∧
        Module.finrank R (subspaceHomology R (S s) 1) = s.card ∧
        (∀ d ≥ 2, IsZero (subspaceHomology R (S s) d)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hEmp : IsEmpty (TopCat.of ↥(S ∅)) := ⟨fun ⟨f, hf⟩ ↦ by simp [S] at hf⟩
      have hz0 := isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp 0
      have hz1 := isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp 1
      have : Subsingleton (subspaceHomology R (S ∅) 0) := ModuleCat.isZero_iff_subsingleton.mp hz0
      have : Subsingleton (subspaceHomology R (S ∅) 1) := ModuleCat.isZero_iff_subsingleton.mp hz1
      refine ⟨inferInstance, Module.Finite.of_finite, ?_, inferInstance, Module.Finite.of_finite,
        ?_, fun d _ ↦ isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp d⟩ <;>
        simp [Module.finrank_zero_of_subsingleton]
    | @insert j s hj ih =>
      have hSu : S (insert j s) = torus2OuterLoop (p j) ∪ S s := by
        ext f
        simp only [S, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert]
        rw [mem_torus2OuterLoop_iff]
        constructor
        · rintro ⟨j', rfl | hj', hf⟩
          · exact Or.inl hf
          · exact Or.inr ⟨j', hj', hf⟩
        · rintro (hf | ⟨j', hj', hf⟩)
          · exact ⟨j, Or.inl rfl, hf⟩
          · exact ⟨j', Or.inr hj', hf⟩
      have hDisj : Disjoint (torus2OuterLoop (p j)) (S s) := by
        rw [Set.disjoint_left]
        rintro f hfj ⟨j', hj', hfj'⟩
        rw [mem_torus2OuterLoop_iff] at hfj
        exact hj ((hp (hfj.symm.trans hfj')) ▸ hj')
      rcases subspaceHomology_of_homeomorph_sphere_pid (torus2OuterLoop (p j))
          (torus2OuterLoopHomeomorph (p j)) R with
        ⟨hO0fr, hO0f, hO0, hO1fr, hO1f, hO1, hOge2⟩
      rcases ih with ⟨hs0fr, hs0f, hs0, hs1fr, hs1f, hs1, hsge2⟩
      have : Module.Free R (subspaceHomology R (torus2OuterLoop (p j)) 0) := hO0fr
      have : Module.Finite R (subspaceHomology R (torus2OuterLoop (p j)) 0) := hO0f
      have : Module.Free R (subspaceHomology R (torus2OuterLoop (p j)) 1) := hO1fr
      have : Module.Finite R (subspaceHomology R (torus2OuterLoop (p j)) 1) := hO1f
      have : Module.Free R (subspaceHomology R (S s) 0) := hs0fr
      have : Module.Finite R (subspaceHomology R (S s) 0) := hs0f
      have : Module.Free R (subspaceHomology R (S s) 1) := hs1fr
      have : Module.Finite R (subspaceHomology R (S s) 1) := hs1f
      rcases subspaceHomology_union_pid R (isClosed_torus2OuterLoop (p j))
        (hS_closed s) hDisj 0 with ⟨hu0fr, hu0f, hu0⟩
      rcases subspaceHomology_union_pid R (isClosed_torus2OuterLoop (p j))
        (hS_closed s) hDisj 1 with ⟨hu1fr, hu1f, hu1⟩
      rw [hSu]
      refine ⟨hu0fr, hu0f, ?_, hu1fr, hu1f, ?_, fun d hd ↦ ?_⟩
      · rw [hu0, hO0, hs0, Finset.card_insert_of_notMem hj]; omega
      · rw [hu1, hO1, hs1, Finset.card_insert_of_notMem hj]; omega
      · exact isZero_subspaceHomology_union_of_isClosed_disjoint R (isClosed_torus2OuterLoop (p j))
          (hS_closed s) hDisj d (hOge2 d hd) (hsge2 d hd)
  have hS_univ : S Finset.univ = torus2PartialGrid p q 0 := by
    rw [torus2PartialGrid_zero]; ext f; simp [S]
  rw [← hS_univ]
  simpa [Finset.card_fin] using hS_hom Finset.univ

private theorem finAppend_injective {m₁ m₂ : ℕ} {α : Type*}
    {f : Fin m₁ → α} {g : Fin m₂ → α} (hf : Function.Injective f)
    (hg : Function.Injective g) (hdisj : Disjoint (Set.range f) (Set.range g)) :
    Function.Injective (Fin.append f g) := by
  intro i j hij
  by_cases hi : i.1 < m₁ <;> by_cases hj : j.1 < m₁
  · have hi_eq : i = Fin.castAdd m₂ ⟨i.1, hi⟩ := Fin.ext rfl
    have hj_eq : j = Fin.castAdd m₂ ⟨j.1, hj⟩ := Fin.ext rfl
    rw [hi_eq, hj_eq, Fin.append_left, Fin.append_left] at hij
    exact Fin.ext (congrArg (Fin.val : Fin m₁ → ℕ) (hf hij))
  · have hi_eq : i = Fin.castAdd m₂ ⟨i.1, hi⟩ := Fin.ext rfl
    have hj_eq : j = Fin.natAdd m₁ ⟨j.1 - m₁, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, hj_eq, Fin.append_left, Fin.append_right] at hij
    exact False.elim (Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hij.symm⟩)
  · have hi_eq : i = Fin.natAdd m₁ ⟨i.1 - m₁, by omega⟩ := Fin.ext (by dsimp; omega)
    have hj_eq : j = Fin.castAdd m₂ ⟨j.1, hj⟩ := Fin.ext rfl
    rw [hi_eq, hj_eq, Fin.append_right, Fin.append_left] at hij
    exact False.elim (Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hij⟩)
  · have hi_le : m₁ ≤ i.1 := not_lt.mp hi
    have hj_le : m₁ ≤ j.1 := not_lt.mp hj
    have hi_eq : i = Fin.natAdd m₁ ⟨i.1 - m₁, by omega⟩ := Fin.ext (by dsimp; omega)
    have hj_eq : j = Fin.natAdd m₁ ⟨j.1 - m₁, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, hj_eq, Fin.append_right, Fin.append_right] at hij
    have hidx := congrArg (Fin.val : Fin m₂ → ℕ) (hg hij)
    dsimp at hidx
    exact Fin.ext (by omega)

private theorem mem_range_finAppend {m₁ m₂ : ℕ} {α : Type*}
    (f : Fin m₁ → α) (g : Fin m₂ → α) (x : α) :
    x ∈ Set.range (Fin.append f g) ↔ x ∈ Set.range f ∨ x ∈ Set.range g := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 < m₁
    · have hi_eq : i = Fin.castAdd m₂ ⟨i.1, hi⟩ := Fin.ext rfl
      rw [hi_eq, Fin.append_left]; exact Or.inl ⟨_, rfl⟩
    · have hi_eq : i = Fin.natAdd m₁ ⟨i.1 - m₁, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq, Fin.append_right]; exact Or.inr ⟨_, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd m₂ i, Fin.append_left f g i⟩
    · exact ⟨Fin.natAdd m₁ j, Fin.append_right f g j⟩

private noncomputable def gridOpenUHomeo {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) (hq : Function.Injective q) {k : ℕ} (hk : k < n) :
    ↥({y : TopCat.of ↥(torus2PartialGrid p q (k + 1)) |
      y.1 ∉ torus2PartialGrid p q k}) ≃ₜ ↥((Set.range p)ᶜ) := by
  let A := torus2PartialGrid p q k
  let qk := q ⟨k, hk⟩
  have hY : torus2PartialGrid p q (k + 1) = A ∪ torus2InnerLoop qk :=
    torus2PartialGrid_succ p q hk
  have hspec : ∀ y : ↥({y : TopCat.of ↥(torus2PartialGrid p q (k + 1)) | y.1 ∉ A}),
      y.1.1 1 = qk ∧ y.1.1 0 ∉ Set.range p := fun y ↦ by
    have hy_mem : y.1.1 ∈ A ∪ torus2InnerLoop qk := (Set.ext_iff.mp hY _).mp y.1.2
    have hL : y.1.1 1 = qk := (mem_torus2InnerLoop_iff _ _).mp (hy_mem.resolve_left y.2)
    exact ⟨hL, fun hp0 ↦ y.2 (Or.inr hp0)⟩
  refine
    { toFun := fun y ↦ ⟨y.1.1 0, (hspec y).2⟩
      invFun := fun z ↦
        ⟨⟨gridPair z.1 qk,
            (Set.ext_iff.mp hY _).mpr (Or.inr ((mem_torus2InnerLoop_iff _ _).mpr rfl))⟩,
          fun hA ↦ by
            rcases hA with ⟨i, hik, hqi⟩ | hp0
            · have heq := congrArg Fin.val (hq hqi)
              dsimp at heq; omega
            · exact z.2 hp0⟩
      left_inv := fun y ↦ by
        apply Subtype.ext; apply Subtype.ext; ext i
        fin_cases i
        · rfl
        · exact (hspec y).1.symm
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun :=
        ((continuous_apply 0).comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine (Continuous.subtype_mk ?_ _).subtype_mk _
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact continuous_subtype_val
        · exact continuous_const }

private noncomputable def gridOpenUVHomeo {m n : ℕ} (p : Fin m → TopCat.sphere.{0} 1)
    (q : Fin n → TopCat.sphere.{0} 1) (hq : Function.Injective q) {k : ℕ} (hk : k < n)
    (r : Fin m → TopCat.sphere.{0} 1) :
    ↥({y : TopCat.of ↥(torus2PartialGrid p q (k + 1)) | y.1 ∉ torus2PartialGrid p q k} ∩
      {y | y.1 ∉ Set.range (fun j : Fin m ↦ gridPair (r j) (q ⟨k, hk⟩))}) ≃ₜ
      ↥((Set.range (Fin.append p r))ᶜ) := by
  let A := torus2PartialGrid p q k
  let qk := q ⟨k, hk⟩
  let B : Set torus2 := Set.range (fun j : Fin m ↦ gridPair (r j) qk)
  have hY : torus2PartialGrid p q (k + 1) = A ∪ torus2InnerLoop qk :=
    torus2PartialGrid_succ p q hk
  have hspec : ∀ y : ↥({y : TopCat.of ↥(torus2PartialGrid p q (k + 1)) | y.1 ∉ A} ∩
      {y | y.1 ∉ B}), y.1.1 1 = qk ∧ y.1.1 0 ∉ Set.range (Fin.append p r) := fun y ↦ by
    have hy_mem : y.1.1 ∈ A ∪ torus2InnerLoop qk := (Set.ext_iff.mp hY _).mp y.1.2
    have hL : y.1.1 1 = qk := (mem_torus2InnerLoop_iff _ _).mp (hy_mem.resolve_left y.2.1)
    refine ⟨hL, fun hpr ↦ ?_⟩
    rw [mem_range_finAppend] at hpr
    rcases hpr with hp0 | ⟨j, hj⟩
    · exact y.2.1 (Or.inr hp0)
    · apply y.2.2
      refine ⟨j, ?_⟩
      ext i
      fin_cases i
      · exact hj
      · exact hL.symm
  refine
    { toFun := fun y ↦ ⟨y.1.1 0, (hspec y).2⟩
      invFun := fun z ↦
        ⟨⟨gridPair z.1 qk,
            (Set.ext_iff.mp hY _).mpr (Or.inr ((mem_torus2InnerLoop_iff _ _).mpr rfl))⟩,
          fun hA ↦ by
            rcases hA with ⟨i, hik, hqi⟩ | hp0
            · have heq := congrArg Fin.val (hq hqi)
              dsimp at heq; omega
            · exact z.2 ((mem_range_finAppend p r z.1).mpr (Or.inl hp0)),
          fun ⟨j, hj⟩ ↦
            z.2 ((mem_range_finAppend p r z.1).mpr
              (Or.inr ⟨j, congrArg (fun f : torus2 ↦ f 0) hj⟩))⟩
      left_inv := fun y ↦ by
        apply Subtype.ext; apply Subtype.ext; ext i
        fin_cases i
        · rfl
        · exact (hspec y).1.symm
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun :=
        ((continuous_apply 0).comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine (Continuous.subtype_mk ?_ _).subtype_mk _
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact continuous_subtype_val
        · exact continuous_const }

private noncomputable def gridOpenVHomotopyEquiv {m n : ℕ} {hm : 1 ≤ m}
    (p : Fin m → TopCat.sphere.{0} 1) (q : Fin n → TopCat.sphere.{0} 1) (hq : Function.Injective q)
    {k : ℕ} (hk : k < n) {hp : Function.Injective p} {C : CutProfile hm p hp} (M : MidData C)
    (H : C(unitInterval × ↥((Set.range M.mid)ᶜ), ↥((Set.range M.mid)ᶜ)))
    (hH0 : ∀ z, H (0, z) = z) (hH1 : ∀ z, (H (1, z)).1 ∈ Set.range p)
    (hHfix : ∀ z, z.1 ∈ Set.range p → ∀ t, H (t, z) = z) :
    ContinuousMap.HomotopyEquiv
      ↥({y : TopCat.of ↥(torus2PartialGrid p q (k + 1)) |
        y.1 ∉ Set.range (fun j : Fin m ↦ gridPair (M.mid j) (q ⟨k, hk⟩))})
      ↥(torus2PartialGrid p q k) := by
  classical
  let A := torus2PartialGrid p q k
  let qk := q ⟨k, hk⟩
  let L := torus2InnerLoop qk
  let B : Set torus2 := Set.range (fun j : Fin m ↦ gridPair (M.mid j) qk)
  let Y := TopCat.of ↥(torus2PartialGrid p q (k + 1))
  let V : Set Y := {y | y.1 ∉ B}
  have hY : torus2PartialGrid p q (k + 1) = A ∪ L := torus2PartialGrid_succ p q hk
  have hA_not_B : ∀ f ∈ A, f ∉ B := by
    intro f hfA ⟨j, hj⟩
    rcases hfA with ⟨i, hik, hfi⟩ | hfp
    · have heq := congrArg Fin.val (hq (hfi.symm.trans (congrArg (· 1) hj.symm)))
      dsimp at heq; omega
    · have h0 : M.mid j = f 0 := congrArg (· 0) hj
      rw [← h0] at hfp
      exact Set.disjoint_left.mp M.mid_disjoint hfp ⟨j, rfl⟩
  have hV_not_r : ∀ (y : ↥V), y.1.1 ∈ L → y.1.1 0 ∉ Set.range M.mid := by
    intro y hyL ⟨j, hj⟩
    apply y.2
    refine ⟨j, ?_⟩
    ext i
    fin_cases i
    · exact hj
    · exact ((mem_torus2InnerLoop_iff _ _).mp hyL).symm
  let vHomFun : unitInterval × ↥V → ↥V := fun q_pt ↦
    if hyA : q_pt.2.1.1 ∈ A then q_pt.2
    else
      have hy_mem : q_pt.2.1.1 ∈ A ∪ L := (Set.ext_iff.mp hY _).mp q_pt.2.1.2
      have hyL : q_pt.2.1.1 ∈ L := hy_mem.resolve_left hyA
      let z' := H (q_pt.1, ⟨q_pt.2.1.1 0, hV_not_r q_pt.2 hyL⟩)
      ⟨⟨gridPair z'.1 qk,
          (Set.ext_iff.mp hY _).mpr (Or.inr ((mem_torus2InnerLoop_iff _ _).mpr rfl))⟩,
        fun ⟨j, hj⟩ ↦ z'.2 ⟨j, congrArg (fun f : torus2 ↦ f 0) hj⟩⟩
  have hvHom_cont : Continuous vHomFun := by
    let K₁ : Set (unitInterval × ↥V) := {q_pt | q_pt.2.1.1 ∈ L}
    let K₂ : Set (unitInterval × ↥V) := {q_pt | q_pt.2.1.1 ∈ A}
    have hK₁_cl : IsClosed K₁ :=
      (isClosed_torus2InnerLoop qk).preimage
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hK₂_cl : IsClosed K₂ :=
      (isClosed_torus2PartialGrid p q k).preimage
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hK_univ : K₁ ∪ K₂ = Set.univ := by
      ext q_pt; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hm : q_pt.2.1.1 ∈ A ∪ L := (Set.ext_iff.mp hY _).mp q_pt.2.1.2
      rcases hm with hA | hL <;> [exact Or.inr hA; exact Or.inl hL]
    let f₁ : K₁ → ↥V := fun u ↦
      let z' := H (u.1.1, ⟨u.1.2.1.1 0, hV_not_r u.1.2 u.2⟩)
      ⟨⟨gridPair z'.1 qk,
          (Set.ext_iff.mp hY _).mpr (Or.inr ((mem_torus2InnerLoop_iff _ _).mpr rfl))⟩,
        fun ⟨j, hj⟩ ↦ z'.2 ⟨j, congrArg (fun f : torus2 ↦ f 0) hj⟩⟩
    have hf₁_cont : Continuous f₁ := by
      refine (Continuous.subtype_mk ?_ _).subtype_mk _
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · refine continuous_subtype_val.comp (H.continuous.comp ?_)
        refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_
        exact ((continuous_apply 0).comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
      · exact continuous_const
    have hf₁_eq : ∀ u : K₁, vHomFun u.1 = f₁ u := fun u ↦ by
      have huL : u.1.2.1.1 1 = qk := (mem_torus2InnerLoop_iff _ _).mp u.2
      by_cases hyA : u.1.2.1.1 ∈ A
      · simp only [vHomFun, hyA, ↓reduceDIte]
        rcases hyA with ⟨i, hik, hqi⟩ | hp0
        · have heq := congrArg Fin.val (hq (huL.symm.trans hqi))
          dsimp at heq; omega
        · have hfix := hHfix ⟨u.1.2.1.1 0, hV_not_r u.1.2 u.2⟩ hp0 u.1.1
          apply Subtype.ext; apply Subtype.ext; ext i
          fin_cases i
          · exact (congrArg Subtype.val hfix).symm
          · exact huL
      · simp only [vHomFun, hyA, ↓reduceDIte, f₁]
    have hcon₁ : ContinuousOn vHomFun K₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hf₁_cont.congr fun u ↦ (hf₁_eq u).symm
    have hcon₂ : ContinuousOn vHomFun K₂ :=
      continuous_snd.continuousOn.congr fun q_pt hq_pt ↦ by
        have hqA : q_pt.2.1.1 ∈ A := hq_pt
        simp only [vHomFun, hqA, ↓reduceDIte]
    rw [← continuousOn_univ, ← hK_univ]
    exact hcon₁.union_of_isClosed hcon₂ hK₁_cl hK₂_cl
  have hv_one_mem : ∀ y : ↥V, (vHomFun (1, y)).1.1 ∈ A := fun y ↦ by
    by_cases hyA : y.1.1 ∈ A
    · simp only [vHomFun, hyA, ↓reduceDIte]
    · simp only [vHomFun, hyA, ↓reduceDIte]; exact Or.inr (hH1 _)
  have hv_zero : ∀ y : ↥V, vHomFun (0, y) = y := fun y ↦ by
    by_cases hyA : y.1.1 ∈ A
    · simp only [vHomFun, hyA, ↓reduceDIte]
    · have hy_mem : y.1.1 ∈ A ∪ L := (Set.ext_iff.mp hY _).mp y.1.2
      have hyL : y.1.1 ∈ L := hy_mem.resolve_left hyA
      simp only [vHomFun, hyA, ↓reduceDIte]
      apply Subtype.ext; apply Subtype.ext; ext i
      fin_cases i
      · exact congrArg Subtype.val (hH0 _)
      · exact ((mem_torus2InnerLoop_iff _ _).mp hyL).symm
  refine
    { toFun :=
        ⟨fun y ↦ ⟨(vHomFun (1, y)).1.1, hv_one_mem y⟩,
          (continuous_subtype_val.comp (continuous_subtype_val.comp
            (hvHom_cont.comp (Continuous.prodMk continuous_const continuous_id)))).subtype_mk _⟩
      invFun :=
        ⟨fun a ↦ ⟨⟨a.1, (Set.ext_iff.mp hY _).mpr (Or.inl a.2)⟩, hA_not_B a.1 a.2⟩,
          (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
      left_inv := ⟨(ContinuousMap.Homotopy.mk ⟨vHomFun, hvHom_cont⟩
        hv_zero (fun _ ↦ rfl)).symm⟩
      right_inv := ⟨ContinuousMap.Homotopy.mk ⟨fun p ↦ p.2, continuous_snd⟩
        (fun a ↦ Subtype.ext (by
          dsimp only [ContinuousMap.comp, ContinuousMap.coe_mk, ContinuousMap.id_apply,
            Function.comp_apply, vHomFun]
          split_ifs with h
          · rfl
          · exact absurd a.2 h))
        (fun _ ↦ rfl)⟩ }

private theorem torus2PartialGrid_succ_homology (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {m n : ℕ} (hm : 1 ≤ m)
    (p : Fin m → TopCat.sphere.{0} 1) (hp : Function.Injective p)
    (q : Fin n → TopCat.sphere.{0} 1) (hq : Function.Injective q)
    {k : ℕ} (hk : k < n) {b₀A b₁A : ℕ}
    (hA0fr : Module.Free R (subspaceHomology R (torus2PartialGrid p q k) 0))
    (hA0f : Module.Finite R (subspaceHomology R (torus2PartialGrid p q k) 0))
    (hA0 : Module.finrank R (subspaceHomology R (torus2PartialGrid p q k) 0) = b₀A)
    (hA1fr : Module.Free R (subspaceHomology R (torus2PartialGrid p q k) 1))
    (hA1f : Module.Finite R (subspaceHomology R (torus2PartialGrid p q k) 1))
    (hA1 : Module.finrank R (subspaceHomology R (torus2PartialGrid p q k) 1) = b₁A)
    (hAge2 : ∀ d ≥ 2, IsZero (subspaceHomology R (torus2PartialGrid p q k) d))
    (hle : m + b₀A ≤ b₁A + (m + m) + 1) :
    Module.Free R (subspaceHomology R (torus2PartialGrid p q (k + 1)) 0) ∧
      Module.Finite R (subspaceHomology R (torus2PartialGrid p q (k + 1)) 0) ∧
      Module.finrank R (subspaceHomology R (torus2PartialGrid p q (k + 1)) 0) = 1 ∧
      Module.Free R (subspaceHomology R (torus2PartialGrid p q (k + 1)) 1) ∧
      Module.Finite R (subspaceHomology R (torus2PartialGrid p q (k + 1)) 1) ∧
      Module.finrank R (subspaceHomology R (torus2PartialGrid p q (k + 1)) 1) =
        b₁A + (m + m) + 1 - (m + b₀A) ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (torus2PartialGrid p q (k + 1)) d)) := by
  let A := torus2PartialGrid p q k
  let qk := q ⟨k, hk⟩
  let Y : TopCat.{0} := TopCat.of ↥(torus2PartialGrid p q (k + 1))
  have : PathConnectedSpace Y :=
    pathConnectedSpace_torus2PartialGrid hm p q (Nat.succ_pos k) hk
  let C := buildCutProfile hm p hp
  let M := buildMidData C
  let Hdata := buildMidRetract M
  let U : Set Y := {y | y.1 ∉ A}
  let V : Set Y := {y | y.1 ∉ Set.range (fun j : Fin m ↦ gridPair (M.mid j) qk)}
  have hU_open : IsOpen U :=
    ((isClosed_torus2PartialGrid p q k).preimage continuous_subtype_val).isOpen_compl
  have hV_open : IsOpen V := by
    have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
    have : T2Space torus2 := Pi.t2Space
    exact ((Set.finite_range _).isClosed.preimage continuous_subtype_val).isOpen_compl
  have hUV : U ∪ V = Set.univ := by
    ext y; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_cases hyA : y.1 ∈ A
    · refine Or.inr ?_
      rintro ⟨j, hj⟩
      rcases hyA with ⟨i, hik, hfi⟩ | hfp
      · have heq := congrArg Fin.val (hq (hfi.symm.trans (congrArg (· 1) hj.symm)))
        dsimp at heq; omega
      · have h0 : M.mid j = y.1 0 := congrArg (fun f : torus2 ↦ f 0) hj
        rw [← h0] at hfp
        exact Set.disjoint_left.mp M.mid_disjoint hfp ⟨j, rfl⟩
    · exact Or.inl hyA
  let eU := gridOpenUHomeo p q hq hk
  rcases subspaceHomology_of_homeomorph_fin_prod_Ioo (R := R) (eU.trans (buildComplHomeo C)) with
    ⟨h0Ufr, h0Uf, h0U, hZ_U⟩
  have h1Usub : Subsingleton (subspaceHomology R U 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (hZ_U 1 le_rfl)
  have h1Ufr : Module.Free R (subspaceHomology R U 1) := inferInstance
  have h1Uf : Module.Finite R (subspaceHomology R U 1) := Module.Finite.of_finite
  have h1U : Module.finrank R (subspaceHomology R U 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hZ_U2 : ∀ d ≥ 2, IsZero (subspaceHomology R U d) := fun d hd ↦ hZ_U d (by omega)
  have hpr_inj : Function.Injective (Fin.append p M.mid) :=
    finAppend_injective hp M.mid_inj M.mid_disjoint
  let eUV := gridOpenUVHomeo p q hq hk M.mid
  rcases subspaceHomology_of_homeomorph_fin_prod_Ioo (R := R)
      (eUV.trans (sphereComplHomeomorph (by omega : 1 ≤ m + m)
        (Fin.append p M.mid) hpr_inj)) with
    ⟨h0UVfr, h0UVf, h0UV, hZ_UV⟩
  let eV := gridOpenVHomotopyEquiv p q hq hk M Hdata.1 Hdata.2.1 Hdata.2.2.1 Hdata.2.2.2
  rcases subspaceHomology_of_homotopyEquiv_pid (R := R) eV
      hA0fr hA0f hA0 hA1fr hA1f hA1 hAge2 with
    ⟨h0Vfr, h0Vf, h0V, h1Vfr, h1Vf, h1V, hZ_V⟩
  rcases singularHomology_mayerVietoris_rank_step_pid R hU_open hV_open hUV
      (by simpa using hle : m + b₀A ≤ 0 + b₁A + (m + m) + 1)
      h0UVfr h0UVf h0UV hZ_UV h0Ufr h0Uf h0U h1Ufr h1Uf h1U hZ_U2 h0Vfr h0Vf h0V
      h1Vfr h1Vf h1V hZ_V with
    ⟨h0Yfr, h0Yf, h0Y, h1Yfr, h1Yf, h1Y, hZY⟩
  exact ⟨h0Yfr, h0Yf, h0Y, h1Yfr, h1Yf, by simpa using h1Y, hZY⟩

/-- Exact singular homology of a disjoint grid `torus2Grid p q` over any PID `R`:
$H_0 \cong R$, $H_1 \cong R^{nm + 1}$, and $H_d = 0$ for all $d \ge 2$. -/
theorem torus2Grid_homology_pid (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m → TopCat.sphere.{0} 1) (hp : Function.Injective p)
    (q : Fin n → TopCat.sphere.{0} 1) (hq : Function.Injective q) :
    Module.Free R (subspaceHomology R (torus2Grid p q) 0) ∧
      Module.Finite R (subspaceHomology R (torus2Grid p q) 0) ∧
      Module.finrank R (subspaceHomology R (torus2Grid p q) 0) = 1 ∧
      Module.Free R (subspaceHomology R (torus2Grid p q) 1) ∧
      Module.Finite R (subspaceHomology R (torus2Grid p q) 1) ∧
      Module.finrank R (subspaceHomology R (torus2Grid p q) 1) = n * m + 1 ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (torus2Grid p q) d)) := by
  have hstep : ∀ k ≤ n,
      Module.Free R (subspaceHomology R (torus2PartialGrid p q k) 0) ∧
        Module.Finite R (subspaceHomology R (torus2PartialGrid p q k) 0) ∧
        Module.finrank R (subspaceHomology R (torus2PartialGrid p q k) 0) =
          (if k = 0 then m else 1) ∧
        Module.Free R (subspaceHomology R (torus2PartialGrid p q k) 1) ∧
        Module.Finite R (subspaceHomology R (torus2PartialGrid p q k) 1) ∧
        Module.finrank R (subspaceHomology R (torus2PartialGrid p q k) 1) =
          (if k = 0 then m else k * m + 1) ∧
        (∀ d ≥ 2, IsZero (subspaceHomology R (torus2PartialGrid p q k) d)) := by
    intro k hk
    induction k with
    | zero => simpa using torus2PartialGrid_zero_homology R p hp q
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨h0fr, h0f, h0, h1fr, h1f, h1, hge2⟩
      have hle : m + (if k = 0 then m else 1) ≤
          (if k = 0 then m else k * m + 1) + (m + m) + 1 := by split_ifs <;> omega
      rcases torus2PartialGrid_succ_homology R hm p hp q hq hk
          h0fr h0f h0 h1fr h1f h1 hge2 hle with ⟨hs0fr, hs0f, hs0, hs1fr, hs1f, hs1, hsge2⟩
      refine ⟨hs0fr, hs0f, by simpa using hs0, hs1fr, hs1f, ?_, hsge2⟩
      rw [hs1]
      by_cases hk0 : k = 0
      · subst hk0; simp; omega
      · simp only [hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hmul : (k + 1) * m = k * m + m := Nat.add_one_mul k m
        omega
  have hn0 : n ≠ 0 := by omega
  rw [← torus2PartialGrid_eq_grid p q]
  simpa [hn0] using hstep n le_rfl

/-- Exact singular homology of a disjoint grid `torus2Grid p q` ($n \ge 1$ inner loops and $m \ge 1$
outer loops on $T^2$): $b_0 = 1$, $b_1 = nm + 1$, and $H_d = 0$ for all $d \ge 2$. -/
theorem torus2Grid_homology (K : Type) [Field K] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m → TopCat.sphere.{0} 1) (hp : Function.Injective p)
    (q : Fin n → TopCat.sphere.{0} 1) (hq : Function.Injective q) :
    Module.Finite K (subspaceHomology K (torus2Grid p q) 0) ∧
      Module.finrank K (subspaceHomology K (torus2Grid p q) 0) = 1 ∧
      Module.Finite K (subspaceHomology K (torus2Grid p q) 1) ∧
      Module.finrank K (subspaceHomology K (torus2Grid p q) 1) = n * m + 1 ∧
      (∀ d ≥ 2, IsZero (subspaceHomology K (torus2Grid p q) d)) :=
  let ⟨_, h0f, h0, _, h1f, h1, hge2⟩ := torus2Grid_homology_pid K hm hn p hp q hq
  ⟨h0f, h0, h1f, h1, hge2⟩

/-- **Concrete Table 3 disjoint-grid theorem**: for any $n \ge 1$ disjoint inner loops and $m \ge 1$
disjoint outer loops on $T^2$, `torus2Grid p q` has $b_0 = 1$, $b_1 = nm + 1$, $H_{\ge 2} = 0$,
$r_1 = 2$, and relative homology rank profile `torusRankProfile 1 (n * m + 1) 2` with
$(H_1, H_2) = (0, nm)$. -/
theorem torus2Grid_relativeHomologyRankProfile (K : Type) [Field K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m → TopCat.sphere.{0} 1) (hp : Function.Injective p)
    (q : Fin n → TopCat.sphere.{0} 1) (hq : Function.Injective q) :
    Module.Finite K (subspaceHomology K (torus2Grid p q) 0) ∧
      Module.finrank K (subspaceHomology K (torus2Grid p q) 0) = 1 ∧
      Module.Finite K (subspaceHomology K (torus2Grid p q) 1) ∧
      Module.finrank K (subspaceHomology K (torus2Grid p q) 1) = n * m + 1 ∧
      (∀ d ≥ 2, IsZero (subspaceHomology K (torus2Grid p q) d)) ∧
      subspaceH₁ImageRank K (torus2Grid p q) = 2 ∧
      relativeHomologyRankProfile K torus2 (torus2Grid p q) =
        torusRankProfile 1 (n * m + 1) 2 ∧
      (relativeHomologyRankProfile K torus2 (torus2Grid p q) 1,
        relativeHomologyRankProfile K torus2 (torus2Grid p q) 2) = (0, n * m) := by
  rcases torus2Grid_homology K hm hn p hp q hq with ⟨h0f, h0, h1f, h1, hge2⟩
  have hInSub : torus2InnerLoop (q ⟨0, hn⟩) ⊆ torus2Grid p q :=
    torus2InnerLoop_subset_torus2Grid p q ⟨0, hn⟩
  have hOutSub : torus2OuterLoop (p ⟨0, hm⟩) ⊆ torus2Grid p q :=
    torus2OuterLoop_subset_torus2Grid p q ⟨0, hm⟩
  have hr₁ : subspaceH₁ImageRank K (torus2Grid p q) = 2 :=
    subspaceH₁ImageRank_eq_two_of_inner_outer K (torus2Grid p q) hInSub hOutSub
  have hne : (torus2Grid p q).Nonempty :=
    ⟨gridPair (p ⟨0, hm⟩) (q ⟨0, hn⟩), hInSub ((mem_torus2InnerLoop_iff _ _).mpr rfl)⟩
  rcases torus_table3_grid_of_homological K (torus2Grid p q) hne n m hn hm
      h0f h0 h1f h1 hge2 hr₁ with
    ⟨hprof, hpair⟩
  exact ⟨h0f, h0, h1f, h1, hge2, hr₁, hprof, hpair⟩

/-! ### 3. Concrete $(2, 2)$ Disjoint-Grid Counterexample to Table 3 -/

/-- Two distinct points `{eastPoint, westPoint}` on $S^1$ for concrete $2 \times 2$ grid
witnesses. -/
noncomputable def grid2Points : Fin 2 → TopCat.sphere.{0} 1 := ![eastPoint, westPoint]

theorem grid2Points_injective : Function.Injective grid2Points := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact False.elim (eastPoint_ne_westPoint hij) |
      exact False.elim (westPoint_ne_eastPoint hij)

/-- **Concrete $(2, 2)$ Table 3 counterexample**: `torus2Grid grid2Points grid2Points` is a genuine
disjoint grid of $2$ inner loops and $2$ outer loops in $T^2$ realizing $b_0 = 1$, $b_1 = 5$,
$r_1 = 2$, and $(H_1, H_2) = (0, 4)$, refuting the printed Table 3 formula $(0, n + m - 1) = (0, 3)$
at $(n, m) = (2, 2)$. -/
theorem torus2Grid_2_2_counterexample (K : Type) [Field K] :
    Module.finrank K (subspaceHomology K (torus2Grid grid2Points grid2Points) 0) = 1 ∧
      Module.finrank K (subspaceHomology K (torus2Grid grid2Points grid2Points) 1) = 5 ∧
      subspaceH₁ImageRank K (torus2Grid grid2Points grid2Points) = 2 ∧
      (relativeHomologyRankProfile K torus2 (torus2Grid grid2Points grid2Points) 1,
        relativeHomologyRankProfile K torus2 (torus2Grid grid2Points grid2Points) 2) = (0, 4) ∧
      (relativeHomologyRankProfile K torus2 (torus2Grid grid2Points grid2Points) 1,
        relativeHomologyRankProfile K torus2 (torus2Grid grid2Points grid2Points) 2) ≠
        (0, 2 + 2 - 1) := by
  rcases torus2Grid_relativeHomologyRankProfile K (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      grid2Points grid2Points_injective grid2Points grid2Points_injective with
    ⟨_, h0, _, h1, _, hr₁, _, hpair⟩
  refine ⟨h0, by simpa using h1, hr₁, by simpa using hpair, ?_⟩
  rw [hpair]; decide

end Papers.arxiv_2404_19710

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Improving Cauchy's
   Theorem in Constructive Analysis", arXiv:2410.11058, https://arxiv.org/abs/2410.11058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2410_11058.Defs
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.Homotopy.Path

/-!
# Path Connectivity, Connectedness, and Simple Connectedness

Formalizes Bridges's standard topological predicates (`BridgesPathConnected`,
`BridgesConnected`, `BridgesSimplyConnected`) from `arXiv:2410.11058`, proves the classical
implications stated in the introduction, and establishes full equivalence with Mathlib's
`IsPreconnected`, `IsPathConnected`, and `IsSimplyConnected` on open subsets of `ℂ`.

## Main declarations

- `BridgesPathConnected`, `BridgesConnected`, `BridgesSimplyConnected`: Bridges's definitions.
- `BridgesPathConnected.bridgesConnected`: path connectedness implies connectedness.
- `isOpen_bridgesConnected_implies_bridgesPathConnected`: open connected subsets of `ℂ` are
  path connected.
- `isSimplyConnected_implies_bridgesSimplyConnected`,
  `bridgesSimplyConnected_iff_isSimplyConnected_of_isOpen`: equivalence between Bridges's
  free-null-homotopy simple connectedness and Mathlib's `IsSimplyConnected`.

## Source correspondence

- `main.tex:154-173`: `BridgesPathConnected`, `BridgesConnected`, `BridgesSimplyConnected`,
  `BridgesPathConnected.bridgesConnected`, and
  `isOpen_bridgesConnected_implies_bridgesPathConnected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_11058

open Set Topology
open scoped unitInterval

section Connectivity

/-- Bridges's *path connectedness* (`main.tex:157-158`): any two points of `U` can be joined by a
path in `U`. -/
def BridgesPathConnected (U : Set ℂ) : Prop :=
  ∀ z₀ ∈ U, ∀ z₁ ∈ U, ∃ γ : ℝ → ℂ, ∃ a b : ℝ, PathIn γ a b U ∧ γ a = z₀ ∧ γ b = z₁

/-- Defining characterization of `BridgesPathConnected`. -/
theorem bridgesPathConnected_def {U : Set ℂ} :
    BridgesPathConnected U ↔
      ∀ z₀ ∈ U, ∀ z₁ ∈ U, ∃ γ : ℝ → ℂ, ∃ a b : ℝ, PathIn γ a b U ∧ γ a = z₀ ∧ γ b = z₁ :=
  Iff.rfl

/-- Bridges's *connectedness* (`main.tex:160-161`): for any two inhabited open subsets `A, B` of `U`
with `U = A ∪ B`, `A ∩ B` is nonempty. -/
def BridgesConnected (U : Set ℂ) : Prop :=
  ∀ A B : Set ℂ, A ⊆ U → B ⊆ U →
    IsOpen ((Subtype.val : U → ℂ) ⁻¹' A) → IsOpen ((Subtype.val : U → ℂ) ⁻¹' B) →
    A.Nonempty → B.Nonempty → U = A ∪ B → (A ∩ B).Nonempty

/-- Defining characterization of `BridgesConnected`. -/
theorem bridgesConnected_def {U : Set ℂ} :
    BridgesConnected U ↔
      ∀ A B : Set ℂ, A ⊆ U → B ⊆ U →
        IsOpen ((Subtype.val : U → ℂ) ⁻¹' A) → IsOpen ((Subtype.val : U → ℂ) ⁻¹' B) →
        A.Nonempty → B.Nonempty → U = A ∪ B → (A ∩ B).Nonempty :=
  Iff.rfl

/-- Bridges's *simple connectedness* (`main.tex:163-164`): `U` is path connected and every closed
path in `U` is null-homotopic. -/
def BridgesSimplyConnected (U : Set ℂ) : Prop :=
  BridgesPathConnected U ∧ ∀ γ : ℝ → ℂ, ∀ a b : ℝ,
    PathIn γ a b U → γ a = γ b → IsNullHomotopic U a b γ

/-- Defining characterization of `BridgesSimplyConnected`. -/
theorem bridgesSimplyConnected_def {U : Set ℂ} :
    BridgesSimplyConnected U ↔
      BridgesPathConnected U ∧ ∀ γ : ℝ → ℂ, ∀ a b : ℝ,
        PathIn γ a b U → γ a = γ b → IsNullHomotopic U a b γ :=
  Iff.rfl

/-- Bridges's `BridgesConnected U` is equivalent to Mathlib's `IsPreconnected U`. -/
theorem bridgesConnected_iff_isPreconnected {U : Set ℂ} :
    BridgesConnected U ↔ IsPreconnected U := by
  constructor
  · intro hBc u v hu hv hUuv huU hvU
    have hAu : IsOpen ((Subtype.val : U → ℂ) ⁻¹' (U ∩ u)) := by
      simpa only [Set.preimage_inter, Subtype.coe_preimage_self, Set.univ_inter] using
        hu.preimage continuous_subtype_val
    have hBv : IsOpen ((Subtype.val : U → ℂ) ⁻¹' (U ∩ v)) := by
      simpa only [Set.preimage_inter, Subtype.coe_preimage_self, Set.univ_inter] using
        hv.preimage continuous_subtype_val
    have hcov : U = (U ∩ u) ∪ (U ∩ v) := by
      rw [← Set.inter_union_distrib_left]
      exact (Set.inter_eq_left.mpr hUuv).symm
    obtain ⟨z, hzu, hzv⟩ := hBc (U ∩ u) (U ∩ v) Set.inter_subset_left Set.inter_subset_left
      hAu hBv huU hvU hcov
    exact ⟨z, hzu.1, hzu.2, hzv.2⟩
  · intro hU A B hAU hBU hAo hBo hAne hBne hcov
    rw [isOpen_induced_iff] at hAo hBo
    obtain ⟨u, hu, huA⟩ := hAo
    obtain ⟨v, hv, hvB⟩ := hBo
    have hUAu : U ∩ u = A := by
      ext z
      constructor
      · rintro ⟨hzU, hzu⟩
        have hzpre : (⟨z, hzU⟩ : U) ∈ Subtype.val ⁻¹' u := hzu
        rw [huA] at hzpre
        exact hzpre
      · intro hzA
        have hzpre : (⟨z, hAU hzA⟩ : U) ∈ Subtype.val ⁻¹' A := hzA
        rw [← huA] at hzpre
        exact ⟨hAU hzA, hzpre⟩
    have hUBv : U ∩ v = B := by
      ext z
      constructor
      · rintro ⟨hzU, hzv⟩
        have hzpre : (⟨z, hzU⟩ : U) ∈ Subtype.val ⁻¹' v := hzv
        rw [hvB] at hzpre
        exact hzpre
      · intro hzB
        have hzpre : (⟨z, hBU hzB⟩ : U) ∈ Subtype.val ⁻¹' B := hzB
        rw [← hvB] at hzpre
        exact ⟨hBU hzB, hzpre⟩
    have hUuv : U ⊆ u ∪ v := by
      intro z hzU
      have hz' := hzU
      rw [hcov] at hz'
      rcases hz' with hzA | hzB
      · exact Or.inl (hUAu ▸ hzA).2
      · exact Or.inr (hUBv ▸ hzB).2
    obtain ⟨z, hzU, hzu, hzv⟩ := hU u v hu hv hUuv (hUAu.symm ▸ hAne) (hUBv.symm ▸ hBne)
    exact ⟨z, hUAu ▸ ⟨hzU, hzu⟩, hUBv ▸ ⟨hzU, hzv⟩⟩

/-- Path connectedness implies connectedness (`main.tex:171`). -/
theorem BridgesPathConnected.bridgesConnected {U : Set ℂ} (h : BridgesPathConnected U) :
    BridgesConnected U := by
  rw [bridgesConnected_iff_isPreconnected]
  intro u v hu hv hUuv ⟨z₀, hz₀U, hz₀u⟩ ⟨z₁, hz₁U, hz₁v⟩
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := h z₀ hz₀U z₁ hz₁U
  have hpre : IsPreconnected (γ '' Set.Icc a b) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  obtain ⟨z, ⟨t, ht, rfl⟩, hzu, hzv⟩ := hpre u v hu hv
    (fun z ⟨t, ht, htz⟩ ↦ hUuv (htz ▸ hγ.mapsTo ht))
    ⟨z₀, ⟨a, left_mem_Icc.mpr hγ.lt.le, ha⟩, hz₀u⟩
    ⟨z₁, ⟨b, right_mem_Icc.mpr hγ.lt.le, hb⟩, hz₁v⟩
  exact ⟨γ t, hγ.mapsTo ht, hzu, hzv⟩

/-- For a nonempty open set `U ⊆ ℂ`, `BridgesPathConnected U` is equivalent to Mathlib's
`IsPathConnected U`. -/
theorem bridgesPathConnected_iff_isPathConnected_of_isOpen {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) : BridgesPathConnected U ↔ IsPathConnected U := by
  constructor
  · intro h
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
    obtain ⟨γ, a, b, hγ, ha, hb⟩ := h x₀ hx₀ y hy
    have hγ' := hγ.comp_affine
    refine ⟨{
      toFun := fun t : I ↦ γ (a + (b - a) * t)
      continuous_toFun := hγ'.continuousOn.comp_continuous continuous_subtype_val
        (fun t ↦ ⟨t.2.1, t.2.2⟩)
      source' := by simp [ha]
      target' := by simpa only [Set.Icc.coe_one, mul_one, add_sub_cancel] using hb
    }, fun t ↦ hγ'.mapsTo ⟨t.2.1, t.2.2⟩⟩
  · intro h z₀ hz₀ z₁ hz₁
    obtain ⟨p, hp⟩ := h.joinedIn z₀ hz₀ z₁ hz₁
    refine ⟨p.extend, 0, 1, (pathIn_open_iff hU).mpr ⟨zero_lt_one, p.continuous_extend.continuousOn,
      fun t ht ↦ ?_⟩, p.extend_zero, p.extend_one⟩
    rw [Path.extend_apply p ht]
    exact hp ⟨t, ht⟩

/-- Classically, every open connected subset of `ℂ` is path connected (`main.tex:171-173`). -/
theorem isOpen_bridgesConnected_implies_bridgesPathConnected {U : Set ℂ} (hU : IsOpen U)
    (hc : BridgesConnected U) : BridgesPathConnected U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · intro _ hx
    exact False.elim hx
  · rw [bridgesPathConnected_iff_isPathConnected_of_isOpen hU hne]
    exact hU.isConnected_iff_isPathConnected.mp
      ⟨hne, bridgesConnected_iff_isPreconnected.mp hc⟩

/-- Mathlib's `IsSimplyConnected U` on an open set `U ⊆ ℂ` implies Bridges's
`BridgesSimplyConnected U`. -/
theorem isSimplyConnected_implies_bridgesSimplyConnected {U : Set ℂ} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) : BridgesSimplyConnected U := by
  refine ⟨(bridgesPathConnected_iff_isPathConnected_of_isOpen hU hUs.nonempty).mpr
    hUs.isPathConnected, fun γ a b hγ hclosed ↦ ?_⟩
  have hγ' := hγ.comp_affine
  let p : Path (γ a) (γ a) := {
    toFun := fun t : I ↦ γ (a + (b - a) * t)
    continuous_toFun := hγ'.continuousOn.comp_continuous continuous_subtype_val
      (fun t ↦ ⟨t.2.1, t.2.2⟩)
    source' := by simp
    target' := by simpa only [Set.Icc.coe_one, mul_one, add_sub_cancel] using hclosed.symm
  }
  have hpU : ∀ t : I, p t ∈ U := fun t ↦ hγ'.mapsTo ⟨t.2.1, t.2.2⟩
  obtain ⟨F, hFU⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hUs).2
    (γ a) p hpU
  refine (isNullHomotopic_open_iff hU).mpr (isNullHomotopicInOpen_def.mpr ⟨γ a,
    (homotopicClosedPathsInOpen_iff_exists_homotopy hU hγ.lt).mpr
      ⟨hγ.continuousOn, continuousOn_const, hclosed, rfl, ?_⟩⟩)
  have hba : 0 < b - a := sub_pos.mpr hγ.lt
  let ψ : ℝ × ℝ → I × I := fun q ↦
    (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one ((q.2 - a) / (b - a)))
  have hψc : Continuous ψ :=
    (continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp ((continuous_snd.sub continuous_const).div_const _))
  refine ⟨fun q ↦ F (ψ q), (F.continuous.comp hψc).continuousOn, ?_, ?_, ?_, ?_⟩
  · intro t _ x _
    exact hFU (ψ (t, x))
  · intro t _
    have h0 : projIcc 0 1 zero_le_one ((a - a) / (b - a)) = 0 := Subtype.ext (by simp)
    have h1 : projIcc 0 1 zero_le_one ((b - a) / (b - a)) = 1 :=
      Subtype.ext (by simp [div_self hba.ne'])
    simp only [ψ, h0, h1, F.source, F.target]
  · intro x hx
    have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 := Subtype.ext (by simp)
    have hxI : (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (by linarith [hx.2])⟩
    have hux : projIcc 0 1 zero_le_one ((x - a) / (b - a)) = ⟨(x - a) / (b - a), hxI⟩ :=
      projIcc_of_mem zero_le_one hxI
    dsimp only [ψ]
    rw [h0, hux, ContinuousMap.HomotopyWith.apply_zero F]
    change γ (a + (b - a) * ((x - a) / (b - a))) = γ x
    congr 1
    rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]
  · intro x _
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := Subtype.ext (by simp)
    dsimp only [ψ]
    rw [h1, ContinuousMap.HomotopyWith.apply_one F]
    rfl

/-- A free closed-path homotopy in `U` from `p` to a constant path `c` yields a fixed-endpoint
path homotopy `p.Homotopic (Path.refl x₀)` in `↥U`. -/
private theorem path_homotopic_refl_of_free_nullhomotopy {U : Set ℂ} {x₀ : U} (p : Path x₀ x₀)
    {c : ℂ} (hom : ℝ × ℝ → ℂ)
    (hhc : ContinuousOn hom (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hhU : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, hom (t, x) ∈ U)
    (hhcl : ∀ t ∈ Set.Icc (0 : ℝ) 1, hom (t, 0) = hom (t, 1))
    (hh₀ : ∀ x : I, hom (0, x) = (p x : ℂ))
    (hh₁ : ∀ x : I, hom (1, x) = c) :
    p.Homotopic (Path.refl x₀) := by
  have hHcont : Continuous (fun st : I × I ↦
      (⟨hom (st.1, st.2), hhU st.1 st.1.2 st.2 st.2.2⟩ : U)) :=
    Continuous.subtype_mk
      (hhc.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
        (fun st ↦ ⟨⟨st.1.2.1, st.1.2.2⟩, ⟨st.2.2.1, st.2.2.2⟩⟩)) _
  let H : I × I → U := fun st ↦ ⟨hom (st.1, st.2), hhU st.1 st.1.2 st.2 st.2.2⟩
  have hcU : c ∈ U :=
    hh₁ 0 ▸ hhU 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)
  let cU : U := ⟨c, hcU⟩
  let α : Path x₀ cU := {
    toFun := fun s ↦ H (s, 0)
    continuous_toFun := hHcont.comp (continuous_id.prodMk continuous_const)
    source' := Subtype.ext ((hh₀ 0).trans (congrArg Subtype.val p.source))
    target' := Subtype.ext (hh₁ 0)
  }
  let loop (s : I) : Path (α s) (α s) := {
    toFun := fun t ↦ H (s, t)
    continuous_toFun := hHcont.comp (continuous_const.prodMk continuous_id)
    source' := rfl
    target' := Subtype.ext (hhcl s.1 s.2).symm
  }
  let fam (s : I) : Path x₀ x₀ :=
    (α.initialSegmentFamily s).trans ((loop s).trans (α.initialSegmentFamily s).symm)
  have hRev : Continuous ↿(fun s ↦ (α.initialSegmentFamily s).symm) :=
    Path.symm_continuous_family _ (Path.continuous_initialSegmentFamily_uncurry α)
  have hRight : Continuous ↿(fun s ↦ (loop s).trans (α.initialSegmentFamily s).symm) :=
    Path.trans_continuous_family loop hHcont _ hRev
  have hFam : Continuous ↿fam :=
    Path.trans_continuous_family _ (Path.continuous_initialSegmentFamily_uncurry α) _ hRight
  have h01 : (fam 0).Homotopic (fam 1) :=
    ⟨{ toFun := fun st ↦ fam st.1 st.2
       continuous_toFun := hFam
       map_zero_left := fun _ ↦ rfl
       map_one_left := fun _ ↦ rfl
       prop' := fun s t ht ↦ by
         rcases ht with rfl | ht
         · exact (fam s).source.trans (fam 0).source.symm
         · rw [Set.mem_singleton_iff] at ht
           subst ht
           exact (fam s).target.trans (fam 0).target.symm }⟩
  have hp0 : p.Homotopic (fam 0) := by
    have hloop0 : loop 0 = p.cast α.source α.source := by
      ext t
      exact hh₀ t
    have hgen : ∀ (z : U) (q : Path x₀ z) (l : Path z z) (hz : z = x₀),
        q = (Path.refl x₀).cast rfl hz → l = p.cast hz hz →
        p.Homotopic (q.trans (l.trans q.symm)) := by
      rintro z q l rfl rfl rfl
      apply Path.Homotopic.Quotient.exact
      change Path.Homotopic.Quotient.mk p =
        Path.Homotopic.Quotient.mk ((Path.refl z).trans (p.trans (Path.refl z).symm))
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.symm_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_refl]
    exact hgen (α 0) (α.initialSegmentFamily 0) (loop 0) α.source
      (Path.initialSegmentFamily_zero α) hloop0
  have h1refl : (fam 1).Homotopic (Path.refl x₀) := by
    have hloop1 : loop 1 = (Path.refl cU).cast α.target α.target := by
      ext t
      exact hh₁ t
    have hgen : ∀ (z : U) (q : Path x₀ z) (l : Path z z) (hz : z = cU),
        q = α.cast rfl hz → l = (Path.refl cU).cast hz hz →
        (q.trans (l.trans q.symm)).Homotopic (Path.refl x₀) := by
      rintro z q l rfl rfl rfl
      apply Path.Homotopic.Quotient.exact
      change Path.Homotopic.Quotient.mk (α.trans ((Path.refl cU).trans α.symm)) =
        Path.Homotopic.Quotient.mk (Path.refl x₀)
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_symm α)
    exact hgen (α 1) (α.initialSegmentFamily 1) (loop 1) α.target
      (Path.initialSegmentFamily_one α) hloop1
  exact hp0.trans (h01.trans h1refl)

/-- On a nonempty open set `U ⊆ ℂ`, Bridges's simple connectedness (`BridgesSimplyConnected U`)
is equivalent to Mathlib's `IsSimplyConnected U`. -/
theorem bridgesSimplyConnected_iff_isSimplyConnected_of_isOpen {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) : BridgesSimplyConnected U ↔ IsSimplyConnected U := by
  refine ⟨fun hBs ↦ ?_, isSimplyConnected_implies_bridgesSimplyConnected hU⟩
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  refine ⟨(bridgesPathConnected_iff_isPathConnected_of_isOpen hU hne).mp hBs.1, fun x p hpU ↦ ?_⟩
  have hxp : PathIn p.extend 0 1 U :=
    (pathIn_open_iff hU).mpr ⟨zero_lt_one, p.continuous_extend.continuousOn, fun t ht ↦ by
      rw [Path.extend_apply p ht]
      exact hpU ⟨t, ht⟩⟩
  have hpcl : p.extend 0 = p.extend 1 := by simp [p.extend_zero, p.extend_one]
  obtain ⟨c, hc⟩ :=
    isNullHomotopicInOpen_def.mp ((isNullHomotopic_open_iff hU).mp (hBs.2 p.extend 0 1 hxp hpcl))
  obtain ⟨_, _, _, _, hom, hhc, hhU, hhcl, hh₀, hh₁⟩ :=
    (homotopicClosedPathsInOpen_iff_exists_homotopy hU zero_lt_one).mp hc
  have hxU : x ∈ U := p.source ▸ hpU 0
  let xU : U := ⟨x, hxU⟩
  let pU : Path xU xU := p.codRestrict (x := xU) (y := xU) hpU
  have hhom : pU.Homotopic (Path.refl xU) :=
    path_homotopic_refl_of_free_nullhomotopy pU hom hhc
      (fun t ht y hy ↦ hhU t ht y hy) hhcl
      (fun y ↦ (hh₀ y.1 y.2).trans ((Path.extend_apply p y.2).trans
        (Path.codRestrict_coe (x := xU) (y := xU) p hpU y).symm))
      (fun y ↦ hh₁ y.1 y.2)
  obtain ⟨F⟩ := hhom
  refine ⟨(F.map ⟨Subtype.val, continuous_subtype_val⟩).cast
    (Path.map_codRestrict (x := xU) (y := xU) p hpU)
    (Path.map_refl continuous_subtype_val xU), fun t ↦ (F t).2⟩

end Connectivity

end Papers.arxiv_2410_11058

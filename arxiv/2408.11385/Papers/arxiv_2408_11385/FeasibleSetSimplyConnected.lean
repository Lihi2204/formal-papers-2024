module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2408_11385.FeasibleSetSimplyConnectedBounds

import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic

/-!
# Simply Connected Proper-Subset Feasible Region: Topological Proof

Section 6 (`secTheFeasibleSet`, Figure `FigConnectedness` Example 3) of the paper: proof via
deformation retractions and Seifert–van Kampen (`TauCeti.simplyConnectedSpace_of_interior_union`)
that the admissible `(s, t)`-region for `simplyConnLeaves` is simply connected in both the
midpoint-centered and standard `y`-coordinate bisector parametrizations.

## Main declarations

- `Papers.«arxiv-2408.11385».simplyConn_isSimplyConnected`: simple connectedness of
  `simplyConnAdmissible`.
- `Papers.«arxiv-2408.11385».simplyConn_std_isSimplyConnected`: simple connectedness of the
  standard `y`-coordinate admissible `(s, t)`-region for `simplyConnLeaves`.

## Source correspondence

- `secTheFeasibleSet`, `FigConnectedness` (`arXiv:2408.11385v1`,
  `Length-minimizing_LED_Trees_0824.tex`): `simplyConn_isSimplyConnected`,
  `simplyConn_std_isSimplyConnected`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_11385

section SimplyConnectedTopology

private lemma isSimplyConnected_inter_union_of_isOpen {S U V : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hV_open : IsOpen V) (hU_sc : IsSimplyConnected (S ∩ U))
    (hV_sc : IsSimplyConnected (S ∩ V)) (hUV_pc : IsPathConnected (S ∩ (U ∩ V))) :
    IsSimplyConnected (S ∩ (U ∪ V)) := by
  let X := ↥(S ∩ (U ∪ V))
  let U' : Set X := Subtype.val ⁻¹' U
  let V' : Set X := Subtype.val ⁻¹' V
  have hU'_open : IsOpen U' := hU_open.preimage continuous_subtype_val
  have hV'_open : IsOpen V' := hV_open.preimage continuous_subtype_val
  have hCover : interior U' ∪ interior V' = Set.univ := by
    rw [hU'_open.interior_eq, hV'_open.interior_eq]; ext x
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true, U', V']; exact x.2.2
  let eU : ↥U' ≃ₜ ↥(S ∩ U) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.1, Or.inl x.2.2⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eV : ↥V' ≃ₜ ↥(S ∩ V) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.1, Or.inr x.2.2⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eUV : ↥(S ∩ (U ∩ V)) ≃ₜ ↥(U' ∩ V') :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1, Or.inl x.2.2.1⟩, x.2.2.1, x.2.2.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have : SimplyConnectedSpace ↥(S ∩ U) := hU_sc; have : SimplyConnectedSpace ↥(S ∩ V) := hV_sc
  have : SimplyConnectedSpace ↥U' := eU.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace ↥V' := eV.toHomotopyEquiv.simplyConnectedSpace
  have : PathConnectedSpace ↥(S ∩ (U ∩ V)) := isPathConnected_iff_pathConnectedSpace.1 hUV_pc
  exact TauCeti.simplyConnectedSpace_of_interior_union hCover
    (isPathConnected_iff_pathConnectedSpace.2 eUV.pathConnectedSpace)

private lemma convex_comb_mem_uIcc {a b θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) * a + θ * b ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc]; rcases le_total a b with h | h
  · exact Or.inl ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
  · exact Or.inr ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩

private lemma convex_comb_lt {a b c θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a < c) (hb : b < c) : (1 - θ) * a + θ * b < c := by
  have := sub_nonneg.mpr hθ.2
  have hpos : 0 < (1 - θ) * (c - a) + θ * (c - b) := by
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · linarith
    · positivity
  nlinarith [mul_nonneg hθ.1 (sub_pos.mpr hb).le, mul_nonneg this (sub_pos.mpr ha).le, hpos]

private lemma convex_comb_gt {a b c θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : c < a) (hb : c < b) : c < (1 - θ) * a + θ * b := by
  have := convex_comb_lt hθ (neg_lt_neg ha) (neg_lt_neg hb); linarith

private lemma mem_uIcc_gt {a b c x : ℝ} (ha : c < a) (hb : c < b) (hx : x ∈ Set.uIcc a b) :
    c < x := by rcases Set.mem_uIcc.1 hx with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

private lemma mem_uIcc_lt {a b c x : ℝ} (ha : a < c) (hb : b < c) (hx : x ∈ Set.uIcc a b) :
    x < c := by rcases Set.mem_uIcc.1 hx with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

private lemma homotopic_of_seg {W : Set (ℝ × ℝ)} (f g : C(↥W, ↥W))
    (hseg : ∀ (x : ↥W) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
      ((1 - θ) * (f x).1.1 + θ * (g x).1.1, (1 - θ) * (f x).1.2 + θ * (g x).1.2) ∈ W) :
    f.Homotopic g := by
  have ht : Continuous fun p : unitInterval × ↥W ↦ (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous fun p : unitInterval × ↥W ↦ (f p.2).1 :=
    continuous_subtype_val.comp (f.continuous.comp continuous_snd)
  have hg : Continuous fun p : unitInterval × ↥W ↦ (g p.2).1 :=
    continuous_subtype_val.comp (g.continuous.comp continuous_snd)
  let H : C(unitInterval × ↥W, ↥W) :=
    ⟨fun p ↦ ⟨((1 - (p.1 : ℝ)) * (f p.2).1.1 + (p.1 : ℝ) * (g p.2).1.1,
        (1 - (p.1 : ℝ)) * (f p.2).1.2 + (p.1 : ℝ) * (g p.2).1.2), hseg p.2 p.1.1 p.1.2⟩,
      Continuous.subtype_mk ((((continuous_const.sub ht).mul (continuous_fst.comp hf)).add
        (ht.mul (continuous_fst.comp hg))).prodMk
        (((continuous_const.sub ht).mul (continuous_snd.comp hf)).add
          (ht.mul (continuous_snd.comp hg)))) _⟩
  exact ⟨⟨H, fun x ↦ by ext <;> simp [H], fun x ↦ by ext <;> simp [H]⟩⟩

private lemma homotopic_vert_push {W : Set (ℝ × ℝ)} (f : C(↥W, ↥W)) (φ : ℝ × ℝ → ℝ)
    (hφ : Continuous φ) (hmem : ∀ x : ↥W, ((f x).1.1, φ (f x).1) ∈ W)
    (hvert : ∀ (x : ↥W) (τ : ℝ), τ ∈ Set.uIcc (f x).1.2 (φ (f x).1) → ((f x).1.1, τ) ∈ W) :
    ∃ g : C(↥W, ↥W), (∀ x, (g x).1 = ((f x).1.1, φ (f x).1)) ∧ f.Homotopic g := by
  have hf := continuous_subtype_val.comp f.continuous
  let g : C(↥W, ↥W) := ⟨fun x ↦ ⟨((f x).1.1, φ (f x).1), hmem x⟩,
    Continuous.subtype_mk ((continuous_fst.comp hf).prodMk (hφ.comp hf)) _⟩
  refine ⟨g, fun _ ↦ rfl, homotopic_of_seg f g fun x θ hθ ↦ ?_⟩
  rw [show (1 - θ) * (f x).1.1 + θ * (g x).1.1 = (f x).1.1 by dsimp [g]; ring]
  exact hvert x _ (convex_comb_mem_uIcc hθ)

private lemma homotopic_horiz_push {W : Set (ℝ × ℝ)} (f : C(↥W, ↥W)) (ψ : ℝ × ℝ → ℝ)
    (hψ : Continuous ψ) (hmem : ∀ x : ↥W, (ψ (f x).1, (f x).1.2) ∈ W)
    (hhoriz : ∀ (x : ↥W) (σ : ℝ), σ ∈ Set.uIcc (f x).1.1 (ψ (f x).1) → (σ, (f x).1.2) ∈ W) :
    ∃ g : C(↥W, ↥W), (∀ x, (g x).1 = (ψ (f x).1, (f x).1.2)) ∧ f.Homotopic g := by
  have hf := continuous_subtype_val.comp f.continuous
  let g : C(↥W, ↥W) := ⟨fun x ↦ ⟨(ψ (f x).1, (f x).1.2), hmem x⟩,
    Continuous.subtype_mk ((hψ.comp hf).prodMk (continuous_snd.comp hf)) _⟩
  refine ⟨g, fun _ ↦ rfl, homotopic_of_seg f g fun x θ hθ ↦ ?_⟩
  rw [show (1 - θ) * (f x).1.2 + θ * (g x).1.2 = (f x).1.2 by dsimp [g]; ring]
  exact hhoriz x _ (convex_comb_mem_uIcc hθ)

private lemma isSimplyConnected_of_homotopic_const {W : Set (ℝ × ℝ)} {f : C(↥W, ↥W)}
    (hf : (ContinuousMap.id ↥W).Homotopic f) (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ W)
    (hseg : ∀ (x : ↥W) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
      ((1 - θ) * (f x).1.1 + θ * p₀.1, (1 - θ) * (f x).1.2 + θ * p₀.2) ∈ W) :
    IsSimplyConnected W :=
  have : ContractibleSpace ↥W := (contractible_iff_id_nullhomotopic ↥W).2
    ⟨⟨p₀, hp₀⟩, hf.trans (homotopic_of_seg f (ContinuousMap.const ↥W ⟨p₀, hp₀⟩) hseg)⟩
  SimplyConnectedSpace.ofContractible ↥W

private lemma joinedIn_horiz {W : Set (ℝ × ℝ)} {s₁ s₂ t : ℝ}
    (hseg : ∀ σ ∈ Set.uIcc s₁ s₂, (σ, t) ∈ W) : JoinedIn W (s₁, t) (s₂, t) :=
  JoinedIn.ofLine (f := fun θ : ℝ ↦ ((1 - θ) * s₁ + θ * s₂, t)) (by fun_prop) (by simp)
    (by simp) (by rintro _ ⟨θ, hθ, rfl⟩; exact hseg _ (convex_comb_mem_uIcc hθ))

private lemma joinedIn_vert {W : Set (ℝ × ℝ)} {s t₁ t₂ : ℝ}
    (hseg : ∀ τ ∈ Set.uIcc t₁ t₂, (s, τ) ∈ W) : JoinedIn W (s, t₁) (s, t₂) :=
  JoinedIn.ofLine (f := fun θ : ℝ ↦ (s, (1 - θ) * t₁ + θ * t₂)) (by fun_prop) (by simp)
    (by simp) (by rintro _ ⟨θ, hθ, rfl⟩; exact hseg _ (convex_comb_mem_uIcc hθ))

private lemma joinedIn_seg {W : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ((1 - θ) * p.1 + θ * q.1, (1 - θ) * p.2 + θ * q.2) ∈ W) :
    JoinedIn W p q :=
  JoinedIn.ofLine (f := fun θ : ℝ ↦ ((1 - θ) * p.1 + θ * q.1, (1 - θ) * p.2 + θ * q.2))
    (by fun_prop) (by simp) (by simp) (by rintro _ ⟨θ, hθ, rfl⟩; exact hseg θ hθ)

private noncomputable def scU1 : Set (ℝ × ℝ) := {p | p.1 < 13 / 20 ∧ scGamma p.1 < p.2}
private noncomputable def scU2 : Set (ℝ × ℝ) := {p | p.1 < 13 / 20 ∧ p.2 < scGamma p.1}
private def scU3 : Set (ℝ × ℝ) := {p | 3 / 5 < p.1 ∧ p.2 < 19 / 10}
private def scU4 : Set (ℝ × ℝ) := {p | 3 / 5 < p.1 ∧ p.1 < 13 / 10 ∧ 37 / 20 < p.2}
private def scU5 : Set (ℝ × ℝ) := {p | 13 / 10 < p.1 ∧ 37 / 20 < p.2}
private def scU345 : Set (ℝ × ℝ) := {p | 3 / 5 < p.1}

private lemma isOpen_scU1 : IsOpen scU1 := by
  have hgam : Continuous scGamma := by
    rw [show scGamma = fun s ↦ max (0 : ℝ) ((11 / 20 : ℝ) * s) from funext scGamma_def]
    exact continuous_const.max (continuous_const.mul continuous_id)
  exact (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (hgam.comp continuous_fst) continuous_snd)

private lemma isOpen_scU2 : IsOpen scU2 := by
  have hgam : Continuous scGamma := by
    rw [show scGamma = fun s ↦ max (0 : ℝ) ((11 / 20 : ℝ) * s) from funext scGamma_def]
    exact continuous_const.max (continuous_const.mul continuous_id)
  exact (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_snd (hgam.comp continuous_fst))

private lemma isOpen_scU3 : IsOpen scU3 :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
private lemma isOpen_scU4 : IsOpen scU4 := (isOpen_lt continuous_const continuous_fst).inter
  ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd))
private lemma isOpen_scU5 : IsOpen scU5 :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
private lemma isOpen_scU345 : IsOpen scU345 := isOpen_lt continuous_const continuous_fst

private lemma isSimplyConnected_U1 : IsSimplyConnected (simplyConnAdmissible ∩ scU1) := by
  let W := simplyConnAdmissible ∩ scU1
  have h1 : ∀ {s : ℝ}, s < 13 / 20 → (s, (1 : ℝ)) ∈ W := fun hs ↦
    ⟨sc_mem_one _, hs, scGamma_lt_one hs⟩
  obtain ⟨f, hf_eq, hf_hom⟩ := homotopic_vert_push (ContinuousMap.id ↥W) (fun _ ↦ 1)
    continuous_const (fun x ↦ h1 x.2.2.1) fun x τ hτ ↦ by
      dsimp only [ContinuousMap.id_apply] at hτ ⊢
      exact ⟨sc_above_vert x.2.2.1 x.2.2.2 x.2.1 hτ, x.2.2.1,
        mem_uIcc_gt x.2.2.2 (scGamma_lt_one x.2.2.1) hτ⟩
  refine isSimplyConnected_of_homotopic_const hf_hom ((0 : ℝ), (1 : ℝ)) (h1 (by norm_num))
    fun x θ hθ ↦ ?_
  have hx1 : (f x).1.1 < 13 / 20 := by rw [hf_eq]; exact x.2.2.1
  dsimp only; rw [show (1 - θ) * (f x).1.2 + θ * 1 = 1 by rw [hf_eq]; ring]
  exact h1 (convex_comb_lt hθ hx1 (by norm_num))

private lemma isSimplyConnected_U2 : IsSimplyConnected (simplyConnAdmissible ∩ scU2) := by
  let W := simplyConnAdmissible ∩ scU2
  obtain ⟨f, hf_eq, hf_hom⟩ := homotopic_vert_push (ContinuousMap.id ↥W)
    (fun p ↦ min p.2 (p.1 - 2)) (continuous_snd.min (continuous_fst.sub continuous_const))
    (fun x ↦ ⟨sc_below_down x.2.2.1 x.2.2.2 x.2.1 (min_le_left _ _), x.2.2.1,
      lt_of_le_of_lt (min_le_left _ _) x.2.2.2⟩)
    (fun x τ hτ ↦ by
      dsimp only [ContinuousMap.id_apply] at hτ ⊢
      have hle : τ ≤ x.1.2 := (Set.uIcc_of_ge (min_le_left x.1.2 (x.1.1 - 2)) ▸ hτ).2
      exact ⟨sc_below_down x.2.2.1 x.2.2.2 x.2.1 hle, x.2.2.1, lt_of_le_of_lt hle x.2.2.2⟩)
  refine isSimplyConnected_of_homotopic_const hf_hom ((0 : ℝ), (-2 : ℝ))
    ⟨(sc_below_seg_mem (by norm_num) (by norm_num)).1, by norm_num,
      (sc_below_seg_mem (by norm_num) (by norm_num)).2⟩ fun x θ hθ ↦ ?_
  have hx1 : (f x).1.1 < 13 / 20 := by rw [hf_eq]; exact x.2.2.1
  have hx2 : (f x).1.2 ≤ (f x).1.1 - 2 := by rw [hf_eq]; exact min_le_right _ _
  have hs : (1 - θ) * (f x).1.1 + θ * 0 < 13 / 20 := convex_comb_lt hθ hx1 (by norm_num)
  have ht : (1 - θ) * (f x).1.2 + θ * (-2) ≤ ((1 - θ) * (f x).1.1 + θ * 0) - 2 := by
    nlinarith [hθ.1, hθ.2]
  dsimp only; exact ⟨(sc_below_seg_mem hs ht).1, hs, (sc_below_seg_mem hs ht).2⟩

private lemma isSimplyConnected_U3 : IsSimplyConnected (simplyConnAdmissible ∩ scU3) := by
  let W := simplyConnAdmissible ∩ scU3
  have h1 : ∀ {s : ℝ}, 3 / 4 ≤ s → (s, (1 : ℝ)) ∈ W := fun hs ↦
    ⟨sc_mem_one _, by linarith, by norm_num⟩
  obtain ⟨f1, hf1_eq, hf1_hom⟩ := homotopic_horiz_push (ContinuousMap.id ↥W)
    (fun p ↦ max p.1 (3 / 4)) (continuous_fst.max continuous_const)
    (fun x ↦ by
      dsimp only [ContinuousMap.id_apply]
      rcases le_or_gt (3 / 4) x.1.1 with hge | hlt
      · rw [max_eq_left hge]; exact x.2
      · rw [max_eq_right hlt.le]; exact ⟨sc_mid_right x.2.2.1.le hlt.le le_rfl x.2.1,
          by norm_num, x.2.2.2⟩)
    (fun x σ hσ ↦ by
      dsimp only [ContinuousMap.id_apply] at hσ ⊢
      rcases le_or_gt (3 / 4) x.1.1 with hge | hlt
      · rw [max_eq_left hge, Set.uIcc_self, Set.mem_singleton_iff] at hσ; rw [hσ]; exact x.2
      · rw [max_eq_right hlt.le, Set.uIcc_of_le hlt.le] at hσ
        exact ⟨sc_mid_right x.2.2.1.le hσ.1 hσ.2 x.2.1, by linarith [hσ.1, x.2.2.1], x.2.2.2⟩)
  obtain ⟨f2, hf2_eq, hf2_hom⟩ := homotopic_vert_push f1 (fun _ ↦ 1) continuous_const
    (fun x ↦ h1 (by rw [hf1_eq]; exact le_max_right _ _))
    (fun x τ hτ ↦ by
      have hge : 3 / 4 ≤ (f1 x).1.1 := by rw [hf1_eq]; exact le_max_right _ _
      have hlt : (f1 x).1.2 < 19 / 10 := by rw [hf1_eq]; exact x.2.2.2
      exact ⟨sc_mid_vert_lt hge hlt (f1 x).2.1 hτ, by linarith, mem_uIcc_lt hlt (by norm_num) hτ⟩)
  refine isSimplyConnected_of_homotopic_const (hf1_hom.trans hf2_hom) ((1 : ℝ), (1 : ℝ))
    (h1 (by norm_num)) fun x θ hθ ↦ ?_
  have hx1 : 3 / 4 ≤ (f2 x).1.1 := by rw [hf2_eq, hf1_eq]; exact le_max_right _ _
  dsimp only; rw [show (1 - θ) * (f2 x).1.2 + θ * 1 = 1 by rw [hf2_eq]; ring]
  exact h1 (by nlinarith [hθ.1, hθ.2])

private lemma isSimplyConnected_U4 : IsSimplyConnected (simplyConnAdmissible ∩ scU4) := by
  let W := simplyConnAdmissible ∩ scU4
  have h1 : ∀ {t : ℝ}, 37 / 20 < t → ((23 / 20 : ℝ), t) ∈ W := fun ht ↦
    ⟨sc_left_strip_mem ⟨by norm_num, by norm_num⟩ (by linarith), by norm_num, by norm_num, ht⟩
  obtain ⟨f, hf_eq, hf_hom⟩ := homotopic_horiz_push (ContinuousMap.id ↥W) (fun _ ↦ 23 / 20)
    continuous_const (fun x ↦ h1 x.2.2.2.2) fun x σ hσ ↦ by
      dsimp only [ContinuousMap.id_apply] at hσ ⊢
      exact ⟨sc_horiz_between_left x.2.2.2.2 x.2.2.1 x.2.2.2.1 x.2.1 hσ,
        mem_uIcc_gt x.2.2.1 (by norm_num) hσ, mem_uIcc_lt x.2.2.2.1 (by norm_num) hσ, x.2.2.2.2⟩
  refine isSimplyConnected_of_homotopic_const hf_hom ((23 / 20 : ℝ), (2 : ℝ)) (h1 (by norm_num))
    fun x θ hθ ↦ ?_
  have hx2 : 37 / 20 < (f x).1.2 := by rw [hf_eq]; exact x.2.2.2.2
  dsimp only; rw [show (1 - θ) * (f x).1.1 + θ * (23 / 20) = 23 / 20 by rw [hf_eq]; ring]
  exact h1 (convex_comb_gt hθ hx2 (by norm_num))

private lemma isSimplyConnected_U5 : IsSimplyConnected (simplyConnAdmissible ∩ scU5) := by
  let W := simplyConnAdmissible ∩ scU5
  have h1 : ∀ {s t : ℝ}, 13 ≤ s → 37 / 20 < t → (s, t) ∈ W := fun hs ht ↦
    ⟨sc_far_right_quad hs (by linarith), by linarith, ht⟩
  obtain ⟨f, hf_eq, hf_hom⟩ := homotopic_horiz_push (ContinuousMap.id ↥W)
    (fun p ↦ max p.1 13) (continuous_fst.max continuous_const)
    (fun x ↦ h1 (le_max_right _ _) x.2.2.2) fun x σ hσ ↦ by
      dsimp only [ContinuousMap.id_apply] at hσ ⊢
      exact ⟨sc_horiz_between_right x.2.2.2 x.2.2.1 x.2.1 hσ,
        mem_uIcc_gt x.2.2.1 (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hσ, x.2.2.2⟩
  refine isSimplyConnected_of_homotopic_const hf_hom ((13 : ℝ), (2 : ℝ))
    (h1 (by norm_num) (by norm_num)) fun x θ hθ ↦ ?_
  have hx1 : 13 ≤ (f x).1.1 := by rw [hf_eq]; exact le_max_right _ _
  have hx2 : 37 / 20 < (f x).1.2 := by rw [hf_eq]; exact x.2.2.2
  exact h1 (by nlinarith [hθ.1, hθ.2]) (convex_comb_gt hθ hx2 (by norm_num))

private lemma isPathConnected_U3_U4 : IsPathConnected (simplyConnAdmissible ∩ (scU3 ∩ scU4)) := by
  let W := simplyConnAdmissible ∩ (scU3 ∩ scU4)
  have had : ∀ {t : ℝ}, ((23 / 20 : ℝ), t) ∈ simplyConnAdmissible := fun {t} ↦
    sc_s_Icc_mem ⟨by norm_num, by norm_num⟩ t
  refine ⟨((23 / 20 : ℝ), (15 / 8 : ℝ)),
    ⟨had, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩, fun ⟨s, t⟩ hp ↦ ?_⟩
  have j1 : JoinedIn W (s, t) (23 / 20, t) := joinedIn_horiz fun σ hσ ↦ by
    have hlo := mem_uIcc_gt hp.2.1.1 (by norm_num) hσ
    have hhi := mem_uIcc_lt hp.2.2.2.1 (by norm_num) hσ
    exact ⟨sc_horiz_between_left hp.2.2.2.2 hp.2.1.1 hp.2.2.2.1 hp.1 hσ,
      ⟨hlo, hp.2.1.2⟩, hlo, hhi, hp.2.2.2.2⟩
  have j2 : JoinedIn W (23 / 20, t) (23 / 20, 15 / 8) := joinedIn_vert fun τ hτ ↦
    ⟨had, ⟨by norm_num, mem_uIcc_lt hp.2.1.2 (by norm_num) hτ⟩, by norm_num, by norm_num,
      mem_uIcc_gt hp.2.2.2.2 (by norm_num) hτ⟩
  exact (j1.trans j2).symm

private lemma isPathConnected_U34_U5 :
    IsPathConnected (simplyConnAdmissible ∩ ((scU3 ∪ scU4) ∩ scU5)) := by
  let W := simplyConnAdmissible ∩ ((scU3 ∪ scU4) ∩ scU5)
  have h1 : ∀ {s t : ℝ}, 13 ≤ s → 37 / 20 < t → t < 19 / 10 → (s, t) ∈ W := fun hs hlo hhi ↦
    ⟨sc_far_right_quad hs (by linarith), ⟨Or.inl ⟨by linarith, hhi⟩, by linarith, hlo⟩⟩
  refine ⟨((13 : ℝ), (15 / 8 : ℝ)), h1 (by norm_num) (by norm_num) (by norm_num),
    fun ⟨s, t⟩ hp ↦ ?_⟩
  have hs : 13 / 10 < s := hp.2.2.1; have ht_lo : 37 / 20 < t := hp.2.2.2
  have ht_hi : t < 19 / 10 := by
    rcases hp.2.1 with h3 | h4
    · exact h3.2
    · exact absurd h4.2.1 (not_lt.mpr hs.le)
  have j1 : JoinedIn W (s, t) (max s 13, t) := joinedIn_horiz fun σ hσ ↦ by
    have hσ_13 := mem_uIcc_gt hs (lt_of_lt_of_le (by norm_num) (le_max_right s 13)) hσ
    have hσ_lo : 3 / 5 < σ := lt_trans (by norm_num) hσ_13
    exact ⟨sc_horiz_between_right ht_lo hs hp.1 hσ, ⟨Or.inl ⟨hσ_lo, ht_hi⟩, hσ_13, ht_lo⟩⟩
  have j2 : JoinedIn W (max s 13, t) (13, 15 / 8) := joinedIn_seg fun θ hθ ↦
    h1 (by nlinarith [hθ.1, hθ.2, le_max_right s 13])
      (convex_comb_gt hθ ht_lo (by norm_num)) (convex_comb_lt hθ ht_hi (by norm_num))
  exact (j1.trans j2).symm

private lemma isPathConnected_U345_U1 :
    IsPathConnected (simplyConnAdmissible ∩ (scU345 ∩ scU1)) := by
  let W := simplyConnAdmissible ∩ (scU345 ∩ scU1)
  have h1 : ∀ {s : ℝ}, 3 / 5 < s → s < 13 / 20 → (s, (1 : ℝ)) ∈ W := fun hlo hhi ↦
    ⟨sc_mem_one _, hlo, hhi, scGamma_lt_one hhi⟩
  refine ⟨((5 / 8 : ℝ), (1 : ℝ)), h1 (by norm_num) (by norm_num), fun ⟨s, t⟩ hp ↦ ?_⟩
  have hs_lo : 3 / 5 < s := hp.2.1
  have j1 : JoinedIn W (s, t) (s, 1) := joinedIn_vert fun τ hτ ↦
    ⟨sc_above_vert hp.2.2.1 hp.2.2.2 hp.1 hτ, hs_lo, hp.2.2.1,
      mem_uIcc_gt hp.2.2.2 (scGamma_lt_one hp.2.2.1) hτ⟩
  have j2 : JoinedIn W (s, 1) (5 / 8, 1) := joinedIn_horiz fun σ hσ ↦
    h1 (mem_uIcc_gt hs_lo (by norm_num) hσ) (mem_uIcc_lt hp.2.2.1 (by norm_num) hσ)
  exact (j1.trans j2).symm

private lemma isPathConnected_U3451_U2 :
    IsPathConnected (simplyConnAdmissible ∩ ((scU345 ∪ scU1) ∩ scU2)) := by
  let W := simplyConnAdmissible ∩ ((scU345 ∪ scU1) ∩ scU2)
  have hbox : ∀ (s t : ℝ), 16 / 25 ≤ s → s < 13 / 20 → t ≤ 1 / 10 → (s, t) ∈ W :=
    fun s t hlo hhi ht ↦ ⟨sc_below_strip_mem ⟨hlo, hhi.le⟩ ht, ⟨Or.inl (show 3 / 5 < s by linarith),
      hhi, lt_of_le_of_lt ht (lt_of_lt_of_le (by linarith) (mul_le_scGamma s))⟩⟩
  refine ⟨((161 / 250 : ℝ), (0 : ℝ)), hbox _ _ (by norm_num) (by norm_num) (by norm_num),
    fun ⟨s, t⟩ hp ↦ ?_⟩
  have hs_lo : 3 / 5 < s := by
    rcases hp.2.1 with h3 | h1
    · exact h3
    · exact absurd hp.2.2.2 (not_lt.mpr h1.2.le)
  have hs_hi : s < 13 / 20 := hp.2.2.1; have ht_g : t < scGamma s := hp.2.2.2
  have hadm1 := sc_below_down hs_hi ht_g hp.1 (min_le_left t (1 / 10))
  have j1 : JoinedIn W (s, t) (s, min t (1 / 10)) := joinedIn_vert fun τ hτ ↦ by
    have hle : τ ≤ t := (Set.uIcc_of_ge (min_le_left t (1 / 10)) ▸ hτ).2
    exact ⟨sc_below_down hs_hi ht_g hp.1 hle, ⟨Or.inl hs_lo, hs_hi, lt_of_le_of_lt hle ht_g⟩⟩
  have j2 : JoinedIn W (s, min t (1 / 10)) (max s (16 / 25), min t (1 / 10)) :=
    joinedIn_horiz fun σ hσ ↦ by
      rcases le_or_gt (16 / 25) s with hge | hlt
      · rw [max_eq_left hge, Set.uIcc_self, Set.mem_singleton_iff] at hσ; rw [hσ]
        exact ⟨hadm1, ⟨Or.inl hs_lo, hs_hi, lt_of_le_of_lt (min_le_left _ _) ht_g⟩⟩
      · rw [max_eq_right hlt.le, Set.uIcc_of_le hlt.le] at hσ
        obtain ⟨hσ1, hσ2⟩ := Set.mem_Icc.1 hσ
        exact ⟨sc_below_right hσ1 hσ2 (min_le_right _ _) hadm1,
          ⟨Or.inl (show 3 / 5 < σ by linarith), show σ < 13 / 20 by linarith,
            lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (by linarith) (mul_le_scGamma σ))⟩⟩
  have j3 : JoinedIn W (max s (16 / 25), min t (1 / 10)) (161 / 250, 0) :=
    joinedIn_seg fun θ hθ ↦ hbox _ _ (by nlinarith [hθ.1, hθ.2, le_max_right s (16 / 25)])
      (convex_comb_lt hθ (max_lt hs_hi (by norm_num)) (by norm_num))
      (by nlinarith [hθ.1, hθ.2, min_le_right t (1 / 10)])
  exact (j1.trans (j2.trans j3)).symm

/-- The midpoint-centered admissible `(s, t)`-region `simplyConnAdmissible` is simply
connected. -/
theorem simplyConn_isSimplyConnected : IsSimplyConnected simplyConnAdmissible := by
  have h34 := isSimplyConnected_inter_union_of_isOpen isOpen_scU3 isOpen_scU4
    isSimplyConnected_U3 isSimplyConnected_U4 isPathConnected_U3_U4
  have h345_union := isSimplyConnected_inter_union_of_isOpen (isOpen_scU3.union isOpen_scU4)
    isOpen_scU5 h34 isSimplyConnected_U5 isPathConnected_U34_U5
  have h345_eq : simplyConnAdmissible ∩ scU345 = simplyConnAdmissible ∩ ((scU3 ∪ scU4) ∪ scU5) := by
    ext ⟨s, t⟩; refine ⟨fun ⟨hadm, hs⟩ ↦ ⟨hadm, ?_⟩, fun ⟨hadm, h⟩ ↦ ⟨hadm, ?_⟩⟩
    · rcases lt_or_ge t (19 / 10) with ht | ht; · exact Or.inl (Or.inl ⟨hs, ht⟩)
      rcases lt_trichotomy s (13 / 10) with hs1 | rfl | hs1
      · exact Or.inl (Or.inr ⟨hs, hs1, by linarith⟩)
      · exact absurd hadm (sc_right_wall_not_mem (by linarith))
      · exact Or.inr ⟨hs1, by linarith⟩
    · rcases h with (⟨h, _⟩ | ⟨h, _, _⟩) | ⟨h, _⟩
      · exact h
      · exact h
      · exact lt_trans (by norm_num) h
  have h345 := h345_eq ▸ h345_union
  have h3451 := isSimplyConnected_inter_union_of_isOpen isOpen_scU345 isOpen_scU1
    h345 isSimplyConnected_U1 isPathConnected_U345_U1
  have hall := isSimplyConnected_inter_union_of_isOpen (isOpen_scU345.union isOpen_scU1)
    isOpen_scU2 h3451 isSimplyConnected_U2 isPathConnected_U3451_U2
  have heq : simplyConnAdmissible ∩ ((scU345 ∪ scU1) ∪ scU2) = simplyConnAdmissible := by
    refine Set.inter_eq_left.mpr fun ⟨s, t⟩ hadm ↦ ?_
    rcases lt_or_ge s (13 / 20) with hs | hs
    · rcases lt_trichotomy t (scGamma s) with ht | rfl | ht
      · exact Or.inr ⟨hs, ht⟩
      · exact absurd hadm (scGamma_not_mem hs.le)
      · exact Or.inl (Or.inr ⟨hs, ht⟩)
    · exact Or.inl (Or.inl (by linarith : (3 / 5 : ℝ) < s))
  rwa [heq] at hall

/-- The standard `y`-coordinate admissible `(s, t)`-region for `simplyConnLeaves` is simply
connected. -/
theorem simplyConn_std_isSimplyConnected :
    IsSimplyConnected {p : ℝ × ℝ | ∃ r : EuclideanSpace ℝ (Fin 2),
      beta4 r (!₂[0, p.1]) (simplyConnY p.2) ∈ feasibleSet simplyConnLeaves} := by
  let f : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.addLeft ((-133 / 200 : ℝ), (-133 / 200 : ℝ))
  have hpre : f ⁻¹' {p : ℝ × ℝ | ∃ r : EuclideanSpace ℝ (Fin 2),
      beta4 r (!₂[0, p.1]) (simplyConnY p.2) ∈ feasibleSet simplyConnLeaves} =
      simplyConnAdmissible := by
    ext ⟨s, t⟩
    have hX : !₂[0, (-133 / 200 : ℝ) + s] = simplyConnXCenter s := by
      rw [simplyConnXCenter_def]
    have hY : simplyConnY ((-133 / 200 : ℝ) + t) = simplyConnYCenter t :=
      simplyConnY_shift_eq t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_simplyConnAdmissible_iff_exists, f,
      Homeomorph.coe_addLeft, Prod.mk_add_mk, hX, hY]
  rw [← f.isSimplyConnected_preimage, hpre]
  exact simplyConn_isSimplyConnected

end SimplyConnectedTopology

end Papers.arxiv_2408_11385

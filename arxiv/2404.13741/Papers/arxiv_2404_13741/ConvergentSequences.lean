module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barría, "Hyperspaces of the
   double arrow", arXiv:2404.13741, https://arxiv.org/abs/2404.13741. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13741.Defs

/-!
# Section 2: Homogeneity of $\mathcal{S}_c(\mathbb{A})$ and $\mathcal{S}_c(\mathbb{S})$

This module formalizes Section 2 of Sebastián Barría, *Hyperspaces of the double arrow*
(`arXiv:2404.13741v1`), proving that the Vietoris hyperspaces of nontrivial convergent sequences
$\mathcal{S}_c(\mathbb{A})$ and $\mathcal{S}_c(\mathbb{S})$ are topologically homogeneous:
- `Papers.«arxiv-2404.13741».DoubleArrow.flipHomeomorph`,
  `Papers.«arxiv-2404.13741».DoubleArrow.iccUpperLowerHomeomorph`,
  `Papers.«arxiv-2404.13741».DoubleArrow.isTopologicallyHomogeneous`: clopen intervals and
  homogeneity of $\mathbb{A}$.
- `Papers.«arxiv-2404.13741».SorgenfreyLine.affineHomeomorph`,
  `Papers.«arxiv-2404.13741».SorgenfreyLine.isTopologicallyHomogeneous`,
  `Papers.«arxiv-2404.13741».SorgenfreyUnitInterval.realIcoHomeomorph`,
  `Papers.«arxiv-2404.13741».SorgenfreyUnitInterval.isTopologicallyHomogeneous`,
  `Papers.«arxiv-2404.13741».sorgenfreyLineHomeomorphUnitInterval`: clopen intervals and
  homogeneity of $\mathbb{S}$ and $[0, 1[_{\mathrm{Sorgenfrey}}$, and
  $\mathbb{S} \simeq_t [0, 1[_{\mathrm{Sorgenfrey}}$.
- `Papers.«arxiv-2404.13741».exists_homeomorph_doubleArrow_image_eq` (Proposition 2.1),
  `Papers.«arxiv-2404.13741».exists_homeomorph_sorgenfreyUnitInterval_image_eq` and
  `Papers.«arxiv-2404.13741».exists_homeomorph_sorgenfreyLine_image_eq` (Proposition 2.2),
  `Papers.«arxiv-2404.13741».isTopologicallyHomogeneous_nontrivialConvSeqHyperspace_doubleArrow`
  (Theorem 1.4, `\label{main5}`), and
  `Papers.«arxiv-2404.13741».isTopologicallyHomogeneous_nontrivialConvSeqHyperspace_sorgenfreyLine`
  (Proposition 2.3, `\label{seqsor}`).
-/

public section

namespace Papers.arxiv_2404_13741

open Cardinal Filter Function Set Topology TopologicalSpace

/-! ### 1. General Clopen-Partition Gluing Helpers -/

private noncomputable def swapClopenFun {X : Type*} [TopologicalSpace X]
    {A : Set X} (e : ↥A ≃ₜ ↥Aᶜ) (x : X) : X := by
  classical
  exact if hx : x ∈ A then (e ⟨x, hx⟩ : X) else (e.symm ⟨x, hx⟩ : X)

private lemma swapClopenFun_mem {X : Type*} [TopologicalSpace X]
    {A : Set X} (e : ↥A ≃ₜ ↥Aᶜ) {x : X} (hx : x ∈ A) :
    swapClopenFun e x = (e ⟨x, hx⟩ : X) := by simp [swapClopenFun, hx]

private lemma swapClopenFun_notMem {X : Type*} [TopologicalSpace X]
    {A : Set X} (e : ↥A ≃ₜ ↥Aᶜ) {x : X} (hx : x ∉ A) :
    swapClopenFun e x = (e.symm ⟨x, hx⟩ : X) := by simp [swapClopenFun, hx]

private lemma swapClopenFun_involutive {X : Type*} [TopologicalSpace X]
    {A : Set X} (e : ↥A ≃ₜ ↥Aᶜ) (x : X) :
    swapClopenFun e (swapClopenFun e x) = x := by
  by_cases hx : x ∈ A
  · rw [swapClopenFun_mem e hx, swapClopenFun_notMem e (e ⟨x, hx⟩).2]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  · rw [swapClopenFun_notMem e hx, swapClopenFun_mem e (e.symm ⟨x, hx⟩).2]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

private lemma continuous_swapClopenFun {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClopen A) (e : ↥A ≃ₜ ↥Aᶜ) :
    Continuous (swapClopenFun e) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hxU
  change swapClopenFun e x ∈ U at hxU
  by_cases hx : x ∈ A
  · rw [swapClopenFun_mem e hx] at hxU
    let W : Set ↥A := e ⁻¹' (Subtype.val ⁻¹' U)
    have hWo : IsOpen W := (hU.preimage continuous_subtype_val).preimage e.continuous
    refine ⟨Subtype.val '' W, ?_, hA.isOpen.isOpenMap_subtype_val W hWo, ⟨⟨x, hx⟩, hxU, rfl⟩⟩
    rintro _ ⟨⟨y, hy⟩, hyW, rfl⟩
    change swapClopenFun e y ∈ U
    rw [swapClopenFun_mem e hy]
    exact hyW
  · rw [swapClopenFun_notMem e hx] at hxU
    let W : Set ↥Aᶜ := e.symm ⁻¹' (Subtype.val ⁻¹' U)
    have hWo : IsOpen W := (hU.preimage continuous_subtype_val).preimage e.symm.continuous
    refine ⟨Subtype.val '' W, ?_, hA.compl.isOpen.isOpenMap_subtype_val W hWo,
      ⟨⟨x, hx⟩, hxU, rfl⟩⟩
    rintro _ ⟨⟨y, hy⟩, hyW, rfl⟩
    change swapClopenFun e y ∈ U
    rw [swapClopenFun_notMem e hy]
    exact hyW

/-- Given a clopen subset $A \subseteq X$ and a homeomorphism $e \colon A \simeq_t A^c$, swapping
$A$ and $A^c$ via $e$ and $e^{-1}$ yields an involutive self-homeomorphism of $X$. -/
private noncomputable def swapClopenHomeomorph {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClopen A) (e : ↥A ≃ₜ ↥Aᶜ) : X ≃ₜ X where
  toFun := swapClopenFun e
  invFun := swapClopenFun e
  left_inv := swapClopenFun_involutive e
  right_inv := swapClopenFun_involutive e
  continuous_toFun := continuous_swapClopenFun hA e
  continuous_invFun := continuous_swapClopenFun hA e

private lemma swapClopenHomeomorph_apply_mem {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClopen A) (e : ↥A ≃ₜ ↥Aᶜ) {x : X} (hx : x ∈ A) :
    swapClopenHomeomorph hA e x = (e ⟨x, hx⟩ : X) :=
  swapClopenFun_mem e hx

private lemma swapClopenHomeomorph_apply_notMem {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClopen A) (e : ↥A ≃ₜ ↥Aᶜ) {x : X} (hx : x ∉ A) :
    swapClopenHomeomorph hA e x = (e.symm ⟨x, hx⟩ : X) :=
  swapClopenFun_notMem e hx

/-! ### 2. Homogeneity and Clopen Intervals of `DoubleArrow` ($\mathbb{A}$) -/

namespace DoubleArrow

/-- Construct a point of `DoubleArrow` from `t : Set.Icc (0 : ℝ) 1` and `s : Bool` satisfying the
boundary conditions `(s = false → 0 < t)` and `(s = true → t < 1)`. -/
def mkOfCoordSide (t : Set.Icc (0 : ℝ) 1) (s : Bool)
    (h0 : s = false → (0 : ℝ) < (t : ℝ)) (h1 : s = true → (t : ℝ) < 1) : DoubleArrow :=
  match s, h0, h1 with
  | false, h0, _ => lower t (h0 rfl)
  | true, _, h1 => upper t (h1 rfl)

@[simp]
lemma coord_mkOfCoordSide (t : Set.Icc (0 : ℝ) 1) (s : Bool)
    (h0 : s = false → (0 : ℝ) < (t : ℝ)) (h1 : s = true → (t : ℝ) < 1) :
    (mkOfCoordSide t s h0 h1).coord = t := by
  cases s <;> simp [mkOfCoordSide]

@[simp]
lemma side_mkOfCoordSide (t : Set.Icc (0 : ℝ) 1) (s : Bool)
    (h0 : s = false → (0 : ℝ) < (t : ℝ)) (h1 : s = true → (t : ℝ) < 1) :
    (mkOfCoordSide t s h0 h1).side = s := by
  cases s <;> simp [mkOfCoordSide]

private def flipFun (p : DoubleArrow) : DoubleArrow :=
  mkOfCoordSide (unitInterval.symm p.coord) (!p.side)
    (fun h ↦ by
      have hp : p.side = true := by cases hps : p.side <;> simp_all
      change (0 : ℝ) < 1 - (p.coord : ℝ)
      linarith [coord_lt_one_of_side_eq_true p hp])
    (fun h ↦ by
      have hp : p.side = false := by cases hps : p.side <;> simp_all
      change 1 - (p.coord : ℝ) < 1
      linarith [coord_pos_of_side_eq_false p hp])

@[simp]
private lemma coord_flipFun (p : DoubleArrow) :
    (flipFun p).coord = unitInterval.symm p.coord := by simp [flipFun]

@[simp]
private lemma side_flipFun (p : DoubleArrow) :
    (flipFun p).side = !p.side := by simp [flipFun]

private lemma flipFun_flipFun (p : DoubleArrow) :
    flipFun (flipFun p) = p := by ext <;> simp

private lemma flipFun_lt_iff {p q : DoubleArrow} :
    flipFun p < flipFun q ↔ q < p := by
  rw [lt_iff, lt_iff]
  simp only [coord_flipFun, side_flipFun, unitInterval.symm_lt_symm, unitInterval.symm_inj]
  have hb : ((!p.side) < !q.side) ↔ q.side < p.side := by
    cases p.side <;> cases q.side <;> decide
  rw [hb, eq_comm]

private lemma continuous_flipFun : Continuous flipFun := by
  rw [OrderTopology.continuous_iff]
  intro a
  refine ⟨?_, ?_⟩
  · convert isOpen_Iio (a := flipFun a) using 1
    ext p
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    conv_lhs => rw [← flipFun_flipFun a]
    exact flipFun_lt_iff
  · convert isOpen_Ioi (a := flipFun a) using 1
    ext p
    simp only [mem_preimage, mem_Iio, mem_Ioi]
    conv_lhs => rw [← flipFun_flipFun a]
    exact flipFun_lt_iff

/-- The order-reversing involution $\langle t, r \rangle \mapsto \langle 1 - t, \neg r \rangle$ on
the double arrow space $\mathbb{A}$, swapping $\bot = \langle 0, 1 \rangle$ and
$\top = \langle 1, 0 \rangle$. -/
private noncomputable def flipHomeomorph : DoubleArrow ≃ₜ DoubleArrow where
  toFun := flipFun
  invFun := flipFun
  left_inv := flipFun_flipFun
  right_inv := flipFun_flipFun
  continuous_toFun := continuous_flipFun
  continuous_invFun := continuous_flipFun

@[simp]
private lemma coord_flipHomeomorph (p : DoubleArrow) :
    (flipHomeomorph p).coord = unitInterval.symm p.coord :=
  coord_flipFun p

@[simp]
private lemma side_flipHomeomorph (p : DoubleArrow) :
    (flipHomeomorph p).side = !p.side :=
  side_flipFun p

@[simp]
private lemma flipHomeomorph_top : flipHomeomorph ⊤ = ⊥ := by ext <;> simp

@[simp]
private lemma flipHomeomorph_bot : flipHomeomorph ⊥ = ⊤ := by ext <;> simp

private lemma upper_zero : upper 0 zero_lt_one = (⊥ : DoubleArrow) := by ext <;> simp

private lemma lower_one : lower 1 zero_lt_one = (⊤ : DoubleArrow) := by ext <;> simp

private def affineCoord (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ),
    by nlinarith [a.2.1, b.2.1, t.2.1, t.2.2, hab.le],
    by nlinarith [a.2.2, b.2.2, t.2.1, t.2.2, hab.le]⟩

@[simp]
private lemma coe_affineCoord (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (t : Set.Icc (0 : ℝ) 1) :
    (affineCoord a b hab t : ℝ) = (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ) :=
  rfl

private noncomputable def affineCoordInv (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (s : Set.Icc (0 : ℝ) 1) (has : (a : ℝ) ≤ (s : ℝ)) (hsb : (s : ℝ) ≤ (b : ℝ)) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
    div_nonneg (sub_nonneg.mpr has) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hsb _)⟩

@[simp]
private lemma coe_affineCoordInv (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (s : Set.Icc (0 : ℝ) 1) (has : (a : ℝ) ≤ (s : ℝ)) (hsb : (s : ℝ) ≤ (b : ℝ)) :
    (affineCoordInv a b hab s has hsb : ℝ) = ((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) :=
  rfl

private def iccUpperLowerToFun (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (p : DoubleArrow) : Set.Icc (upper a ha) (lower b hb) :=
  ⟨mkOfCoordSide (affineCoord a b hab p.coord) p.side
    (fun hs ↦ by
      have hp0 : (0 : ℝ) < (p.coord : ℝ) := coord_pos_of_side_eq_false p hs
      change (0 : ℝ) < (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (p.coord : ℝ)
      nlinarith [a.2.1, sub_pos.mpr hab, hp0])
    (fun hs ↦ by
      have hp1 : (p.coord : ℝ) < 1 := coord_lt_one_of_side_eq_true p hs
      change (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (p.coord : ℝ) < 1
      nlinarith [b.2.2, sub_pos.mpr hab, hp1]),
   by
    refine ⟨?_, ?_⟩
    · rw [le_iff, coord_upper, side_upper, coord_mkOfCoordSide, side_mkOfCoordSide]
      rcases lt_or_eq_of_le p.coord.2.1 with hlt | heq
      · left
        change (a : ℝ) < (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (p.coord : ℝ)
        nlinarith [sub_pos.mpr hab, hlt]
      · right
        have hps : p.side = true := by
          by_contra hne
          have hfalse : p.side = false := Bool.eq_false_iff.mpr hne
          have hpos := coord_pos_of_side_eq_false p hfalse
          linarith
        refine ⟨Subtype.ext ?_, by rw [hps]⟩
        change (a : ℝ) = (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (p.coord : ℝ)
        rw [← heq]
        ring
    · rw [le_iff, coord_lower, side_lower, coord_mkOfCoordSide, side_mkOfCoordSide]
      rcases lt_or_eq_of_le p.coord.2.2 with hlt | heq
      · left
        change (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (p.coord : ℝ) < (b : ℝ)
        nlinarith [sub_pos.mpr hab, hlt]
      · right
        have hps : p.side = false := by
          by_contra hne
          have htrue : p.side = true := Bool.eq_true_of_not_eq_false hne
          have hlt1 := coord_lt_one_of_side_eq_true p htrue
          linarith
        refine ⟨Subtype.ext ?_, by rw [hps]⟩
        change (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (p.coord : ℝ) = (b : ℝ)
        rw [heq]
        ring⟩

@[simp]
private lemma coord_iccUpperLowerToFun (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (p : DoubleArrow) :
    ((iccUpperLowerToFun a b ha hb hab p).1.coord : ℝ) =
      (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (p.coord : ℝ) := by
  simp [iccUpperLowerToFun]

@[simp]
private lemma side_iccUpperLowerToFun (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (p : DoubleArrow) :
    (iccUpperLowerToFun a b ha hb hab p).1.side = p.side := by
  simp [iccUpperLowerToFun]

private lemma coord_le_of_le {p q : DoubleArrow} (h : p ≤ q) :
    (p.coord : ℝ) ≤ (q.coord : ℝ) := by
  rw [le_iff] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact (Subtype.coe_lt_coe.mp hlt).le
  · exact (congrArg Subtype.val heq).le

private noncomputable def iccUpperLowerInvFun (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (q : Set.Icc (upper a ha) (lower b hb)) : DoubleArrow :=
  mkOfCoordSide
    (affineCoordInv a b hab q.1.coord
      (by simpa using coord_le_of_le q.2.1)
      (by simpa using coord_le_of_le q.2.2))
    q.1.side
    (fun hs ↦ by
      have hgt : (a : ℝ) < (q.1.coord : ℝ) := by
        have h1 := q.2.1
        rw [le_iff, coord_upper, side_upper, hs] at h1
        rcases h1 with hlt | ⟨_, hside⟩
        · exact hlt
        · exact (by decide : ¬ (true ≤ false)) hside |>.elim
      rw [coe_affineCoordInv]
      exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr hab))
    (fun hs ↦ by
      have hlt : (q.1.coord : ℝ) < (b : ℝ) := by
        have h2 := q.2.2
        rw [le_iff, coord_lower, side_lower, hs] at h2
        rcases h2 with hlt | ⟨_, hside⟩
        · exact hlt
        · exact (by decide : ¬ (true ≤ false)) hside |>.elim
      rw [coe_affineCoordInv]
      exact (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right hlt _))

@[simp]
private lemma coord_iccUpperLowerInvFun (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (q : Set.Icc (upper a ha) (lower b hb)) :
    ((iccUpperLowerInvFun a b ha hb hab q).coord : ℝ) =
      ((q.1.coord : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
  simp [iccUpperLowerInvFun]

@[simp]
private lemma side_iccUpperLowerInvFun (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (q : Set.Icc (upper a ha) (lower b hb)) :
    (iccUpperLowerInvFun a b ha hb hab q).side = q.1.side := by
  simp [iccUpperLowerInvFun]

/-- For any $0 \le a < b \le 1$, the clopen interval
$[\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq \mathbb{A}$ is order-isomorphic to
$\mathbb{A}$ via the affine rescaling $t \mapsto a + (b - a) t$ on the first coordinate and the
identity on the sheet coordinate. -/
noncomputable def iccUpperLowerOrderIso (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) (hab : (a : ℝ) < (b : ℝ)) :
    DoubleArrow ≃o Set.Icc (upper a ha) (lower b hb) where
  toFun := iccUpperLowerToFun a b ha hb hab
  invFun := iccUpperLowerInvFun a b ha hb hab
  left_inv p := by
    have hne : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr hab.ne'
    ext
    · simp only [coord_iccUpperLowerInvFun, coord_iccUpperLowerToFun]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
    · simp
  right_inv q := by
    have hne : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr hab.ne'
    apply Subtype.ext
    ext
    · simp only [coord_iccUpperLowerToFun, coord_iccUpperLowerInvFun]
      rw [mul_div_cancel₀ _ hne, add_sub_cancel]
    · simp
  map_rel_iff' {p q} := by
    have hpos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
    change (iccUpperLowerToFun a b ha hb hab p).1 ≤ (iccUpperLowerToFun a b ha hb hab q).1 ↔
      p ≤ q
    rw [le_iff, le_iff, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe,
      Subtype.ext_iff, Subtype.ext_iff]
    simp only [coord_iccUpperLowerToFun, side_iccUpperLowerToFun]
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hpos, add_right_inj,
      mul_right_inj' hpos.ne']

/-- For any $0 \le a < b \le 1$, the clopen interval
$[\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq \mathbb{A}$ is homeomorphic to
$\mathbb{A}$. -/
noncomputable def iccUpperLowerHomeomorph (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) (hab : (a : ℝ) < (b : ℝ)) :
    DoubleArrow ≃ₜ Set.Icc (upper a ha) (lower b hb) :=
  (iccUpperLowerOrderIso a b ha hb hab).toHomeomorph

@[simp]
lemma coe_iccUpperLowerHomeomorph_bot (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) (hab : (a : ℝ) < (b : ℝ)) :
    ((iccUpperLowerHomeomorph a b ha hb hab ⊥ :
      Set.Icc (upper a ha) (lower b hb)) : DoubleArrow) = upper a ha := by
  change (iccUpperLowerToFun a b ha hb hab ⊥).1 = upper a ha
  ext <;> simp

/-- Any point $x \in \mathbb{A}$ can be carried to $\bot = \langle 0, 1 \rangle$ by a
self-homeomorphism of $\mathbb{A}$. -/
theorem exists_homeomorph_apply_eq_bot (x : DoubleArrow) :
    ∃ h : DoubleArrow ≃ₜ DoubleArrow, h x = ⊥ := by
  have h_upper : ∀ y : DoubleArrow, y.side = true →
      ∃ h : DoubleArrow ≃ₜ DoubleArrow, h y = ⊥ := by
    intro y hy
    rcases eq_or_lt_of_le y.coord.2.1 with h0 | hpos
    · have hy_bot : y = ⊥ := by
        ext
        · simpa using h0.symm
        · simpa using hy
      exact ⟨Homeomorph.refl DoubleArrow, hy_bot⟩
    · have hy1 : (y.coord : ℝ) < 1 := coord_lt_one_of_side_eq_true y hy
      have hy_eq : y = upper y.coord hy1 := by
        ext <;> simp [hy]
      let A : Set DoubleArrow := Set.Icc (upper 0 zero_lt_one) (lower y.coord hpos)
      let B : Set DoubleArrow := Set.Icc (upper y.coord hy1) (lower 1 zero_lt_one)
      have hA_clopen : IsClopen A := isClopen_Icc_upper_lower 0 y.coord zero_lt_one hpos
      have hB_eq : B = Aᶜ := by
        dsimp [A, B]
        rw [upper_zero, lower_one, Icc_bot, Icc_top,
          Iic_lower_eq_Iio_upper y.coord hpos hy1, compl_Iio]
      have hyB : y ∈ B := by
        rw [hy_eq]
        exact ⟨le_rfl, by rw [lower_one]; exact le_top⟩
      have hyA : y ∉ A := by
        have : y ∈ Aᶜ := hB_eq ▸ hyB
        exact this
      let eA : DoubleArrow ≃ₜ ↥A := iccUpperLowerHomeomorph 0 y.coord zero_lt_one hpos hpos
      let eB : DoubleArrow ≃ₜ ↥B := iccUpperLowerHomeomorph y.coord 1 hy1 zero_lt_one hy1
      let e : ↥A ≃ₜ ↥Aᶜ := eA.symm.trans (eB.trans (Homeomorph.setCongr hB_eq))
      refine ⟨swapClopenHomeomorph hA_clopen e, ?_⟩
      rw [swapClopenHomeomorph_apply_notMem hA_clopen e hyA]
      have hsymm : e.symm ⟨y, hyA⟩ = eA ⊥ := by
        dsimp [e]
        have h1 : (Homeomorph.setCongr hB_eq).symm ⟨y, hyA⟩ = ⟨y, hyB⟩ := rfl
        rw [h1]
        have h2 : eB ⊥ = ⟨y, hyB⟩ := by
          apply Subtype.ext
          rw [coe_iccUpperLowerHomeomorph_bot]
          exact hy_eq.symm
        rw [← h2, eB.symm_apply_apply]
      rw [hsymm, coe_iccUpperLowerHomeomorph_bot, upper_zero]
  by_cases hx : x.side = true
  · exact h_upper x hx
  · have hflip : (flipHomeomorph x).side = true := by
      rw [side_flipHomeomorph]
      cases hxs : x.side <;> simp_all
    obtain ⟨h, hh⟩ := h_upper (flipHomeomorph x) hflip
    exact ⟨flipHomeomorph.trans h, hh⟩

/-- The double arrow space $\mathbb{A}$ is topologically homogeneous (Section 2, p. 3). -/
theorem isTopologicallyHomogeneous : IsTopologicallyHomogeneous DoubleArrow :=
  ⟨fun x y ↦ by
    obtain ⟨hx, hhx⟩ := exists_homeomorph_apply_eq_bot x
    obtain ⟨hy, hhy⟩ := exists_homeomorph_apply_eq_bot y
    refine ⟨hx.trans hy.symm, ?_⟩
    simp [hhx, ← hhy]⟩

end DoubleArrow

/-! ### 3. Homogeneity and Clopen Intervals of `SorgenfreyLine` and `SorgenfreyUnitInterval` -/

namespace SorgenfreyLine

open TopologicalSpace.SorgenfreyLine

private lemma continuous_affine (c d : ℝ) (hd : 0 < d) :
    Continuous (fun x : SorgenfreyLine ↦ ofReal (c + d * x.toReal)) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_exists_Ico]
  intro x hxU
  change ofReal (c + d * x.toReal) ∈ U at hxU
  obtain ⟨b, hxb, hbU⟩ := isOpen_iff_forall_exists_Ico.mp hU _ hxU
  rw [← toReal_lt_toReal, toReal_ofReal] at hxb
  refine ⟨ofReal ((b.toReal - c) / d), ?_, ?_⟩
  · rw [← toReal_lt_toReal, toReal_ofReal, lt_div_iff₀ hd]
    linarith
  · intro y hy
    apply hbU
    simp only [mem_Ico, ← toReal_le_toReal, ← toReal_lt_toReal, toReal_ofReal] at hy ⊢
    rw [lt_div_iff₀ hd] at hy
    refine ⟨?_, by linarith⟩
    nlinarith [hy.1, hd]

/-- Positive-slope affine homeomorphism $x \mapsto c + d x$ of the Sorgenfrey line $\mathbb{S}$. -/
noncomputable def affineHomeomorph (c d : ℝ) (hd : 0 < d) :
    SorgenfreyLine ≃ₜ SorgenfreyLine where
  toFun x := ofReal (c + d * x.toReal)
  invFun y := ofReal (-c / d + d⁻¹ * y.toReal)
  left_inv x := by
    ext
    simp only [toReal_ofReal]
    have hd0 : d ≠ 0 := hd.ne'
    field_simp
    ring
  right_inv y := by
    ext
    simp only [toReal_ofReal]
    have hd0 : d ≠ 0 := hd.ne'
    field_simp
    ring
  continuous_toFun := continuous_affine c d hd
  continuous_invFun := continuous_affine (-c / d) d⁻¹ (inv_pos.mpr hd)

@[simp]
lemma toReal_affineHomeomorph (c d : ℝ) (hd : 0 < d) (x : SorgenfreyLine) :
    (affineHomeomorph c d hd x).toReal = c + d * x.toReal := by
  rfl

@[simp]
lemma toReal_affineHomeomorph_symm (c d : ℝ) (hd : 0 < d) (y : SorgenfreyLine) :
    ((affineHomeomorph c d hd).symm y).toReal = -c / d + d⁻¹ * y.toReal := by
  rfl

/-- The Sorgenfrey line $\mathbb{S}$ is topologically homogeneous. -/
theorem isTopologicallyHomogeneous : IsTopologicallyHomogeneous SorgenfreyLine :=
  ⟨fun x y ↦ by
    refine ⟨affineHomeomorph (y.toReal - x.toReal) 1 zero_lt_one, ?_⟩
    ext
    simp⟩

/-- For any $a < b$ in $\mathbb{R}$, the clopen interval
$[\mathrm{ofReal}\,a, \mathrm{ofReal}\,b[ \subseteq \mathbb{S}$ is homeomorphic to
`SorgenfreyUnitInterval` via the affine map $t \mapsto a + (b - a) t$. -/
noncomputable def icoHomeomorphUnitInterval (a b : ℝ) (hab : a < b) :
    SorgenfreyUnitInterval ≃ₜ Set.Ico (ofReal a) (ofReal b) where
  toFun x :=
    ⟨affineHomeomorph a (b - a) (sub_pos.mpr hab) x.1,
      by
        have hx0 : 0 ≤ x.1.toReal := x.2.1
        have hx1 : x.1.toReal < 1 := x.2.2
        simp only [mem_Ico, ← toReal_le_toReal, ← toReal_lt_toReal,
          toReal_ofReal, toReal_affineHomeomorph]
        exact ⟨by nlinarith, by nlinarith⟩⟩
  invFun y :=
    ⟨(affineHomeomorph a (b - a) (sub_pos.mpr hab)).symm y.1,
      by
        have hya : a ≤ y.1.toReal := y.2.1
        have hyb : y.1.toReal < b := y.2.2
        have hpos : 0 < b - a := sub_pos.mpr hab
        have h1 : -a / (b - a) + (b - a)⁻¹ * y.1.toReal = (y.1.toReal - a) / (b - a) := by
          field_simp [hpos.ne']
          ring
        simp only [mem_Ico, ← toReal_le_toReal, ← toReal_lt_toReal,
          toReal_ofReal, toReal_affineHomeomorph_symm, h1]
        exact ⟨div_nonneg (sub_nonneg.mpr hya) hpos.le,
          (div_lt_one hpos).mpr (sub_lt_sub_right hyb _)⟩⟩
  left_inv x := Subtype.ext ((affineHomeomorph a (b - a) (sub_pos.mpr hab)).left_inv x.1)
  right_inv y := Subtype.ext ((affineHomeomorph a (b - a) (sub_pos.mpr hab)).right_inv y.1)
  continuous_toFun :=
    ((affineHomeomorph a (b - a) (sub_pos.mpr hab)).continuous.comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((affineHomeomorph a (b - a) (sub_pos.mpr hab)).symm.continuous.comp
      continuous_subtype_val).subtype_mk _

end SorgenfreyLine

namespace SorgenfreyUnitInterval

/-- Bottom element $\langle 0 \rangle \in [0, 1[_{\mathrm{Sorgenfrey}}$ as a `BoundedOrder`/
`OrderBot` structure for the Sorgenfrey unit interval. -/
scoped instance instOrderBot : OrderBot SorgenfreyUnitInterval where
  bot := ⟨SorgenfreyLine.ofReal 0, le_rfl, by
    rw [← SorgenfreyLine.toReal_lt_toReal]
    simp⟩
  bot_le x := x.2.1

@[simp]
lemma coe_bot : ((⊥ : SorgenfreyUnitInterval) : SorgenfreyLine) = SorgenfreyLine.ofReal 0 := by
  rfl

lemma toReal_bot : ((⊥ : SorgenfreyUnitInterval) : SorgenfreyLine).toReal = 0 := by
  rfl

/-- The half-open subinterval $[a, b[ \subseteq [0, 1[_{\mathrm{Sorgenfrey}}$ for real endpoints
$a, b \in \mathbb{R}$. -/
def realIco (a b : ℝ) : Set SorgenfreyUnitInterval :=
  {x : SorgenfreyUnitInterval | a ≤ x.1.toReal ∧ x.1.toReal < b}

theorem isClopen_realIco (a b : ℝ) : IsClopen (realIco a b) := by
  have hpre : realIco a b = (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹'
      Set.Ico (SorgenfreyLine.ofReal a) (SorgenfreyLine.ofReal b) := by
    ext x
    simp [realIco, ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal]
  rw [hpre]
  exact (SorgenfreyLine.isClopen_Ico _ _).preimage continuous_subtype_val

/-- For any $0 \le a < b \le 1$, the clopen subinterval
$[a, b[ \subseteq [0, 1[_{\mathrm{Sorgenfrey}}$ is homeomorphic to
`SorgenfreyUnitInterval` via the affine map $t \mapsto a + (b - a) t$. -/
noncomputable def realIcoHomeomorph (a b : ℝ)
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    SorgenfreyUnitInterval ≃ₜ ↥(realIco a b) where
  toFun x :=
    ⟨⟨SorgenfreyLine.affineHomeomorph a (b - a) (sub_pos.mpr hab) x.1,
      by
        have hx0 : 0 ≤ x.1.toReal := x.2.1
        have hx1 : x.1.toReal < 1 := x.2.2
        simp only [mem_Ico, ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal,
          SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_affineHomeomorph]
        exact ⟨by nlinarith, by nlinarith⟩⟩,
     by
      have hx0 : 0 ≤ x.1.toReal := x.2.1
      have hx1 : x.1.toReal < 1 := x.2.2
      change a ≤ a + (b - a) * x.1.toReal ∧ a + (b - a) * x.1.toReal < b
      exact ⟨by nlinarith, by nlinarith⟩⟩
  invFun y :=
    ⟨(SorgenfreyLine.affineHomeomorph a (b - a) (sub_pos.mpr hab)).symm y.1.1,
      by
        have hya : a ≤ y.1.1.toReal := y.2.1
        have hyb : y.1.1.toReal < b := y.2.2
        have hpos : 0 < b - a := sub_pos.mpr hab
        have h1 : -a / (b - a) + (b - a)⁻¹ * y.1.1.toReal = (y.1.1.toReal - a) / (b - a) := by
          field_simp [hpos.ne']
          ring
        simp only [mem_Ico, ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal,
          SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_affineHomeomorph_symm, h1]
        exact ⟨div_nonneg (sub_nonneg.mpr hya) hpos.le,
          (div_lt_one hpos).mpr (sub_lt_sub_right hyb _)⟩⟩
  left_inv x := by
    apply Subtype.ext
    exact (SorgenfreyLine.affineHomeomorph a (b - a) (sub_pos.mpr hab)).left_inv x.1
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact (SorgenfreyLine.affineHomeomorph a (b - a) (sub_pos.mpr hab)).right_inv y.1.1
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    exact (SorgenfreyLine.affineHomeomorph a (b - a) (sub_pos.mpr hab)).continuous.comp
      continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (SorgenfreyLine.affineHomeomorph a (b - a) (sub_pos.mpr hab)).symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)

@[simp]
lemma toReal_realIcoHomeomorph_bot (a b : ℝ)
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    (((realIcoHomeomorph a b ha0 hab hb1 ⊥ : ↥(realIco a b)) :
      SorgenfreyUnitInterval) : SorgenfreyLine).toReal = a := by
  simp [realIcoHomeomorph]

/-- Any point $x \in [0, 1[_{\mathrm{Sorgenfrey}}$ can be carried to $\bot = 0$ by a
self-homeomorphism of $[0, 1[_{\mathrm{Sorgenfrey}}$. -/
theorem exists_homeomorph_apply_eq_bot (x : SorgenfreyUnitInterval) :
    ∃ h : SorgenfreyUnitInterval ≃ₜ SorgenfreyUnitInterval, h x = ⊥ := by
  have hx0 : 0 ≤ x.1.toReal := x.2.1
  have hx1 : x.1.toReal < 1 := x.2.2
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · have hx_bot : x = ⊥ := by
      apply Subtype.ext
      ext
      exact h0.symm
    exact ⟨Homeomorph.refl SorgenfreyUnitInterval, hx_bot⟩
  · let A : Set SorgenfreyUnitInterval := realIco 0 x.1.toReal
    let B : Set SorgenfreyUnitInterval := realIco x.1.toReal 1
    have hA_clopen : IsClopen A := isClopen_realIco 0 x.1.toReal
    have hB_eq : B = Aᶜ := by
      ext y
      have hy0 : 0 ≤ y.1.toReal := y.2.1
      have hy1 : y.1.toReal < 1 := y.2.2
      change (x.1.toReal ≤ y.1.toReal ∧ y.1.toReal < 1) ↔
        ¬ (0 ≤ y.1.toReal ∧ y.1.toReal < x.1.toReal)
      rw [not_and, not_lt]
      exact ⟨fun h _ ↦ h.1, fun h ↦ ⟨h hy0, hy1⟩⟩
    have hxB : x ∈ B := ⟨le_rfl, hx1⟩
    have hxA : x ∉ A := by
      have : x ∈ Aᶜ := hB_eq ▸ hxB
      exact this
    let eA : SorgenfreyUnitInterval ≃ₜ ↥A :=
      realIcoHomeomorph 0 x.1.toReal le_rfl hpos hx1.le
    let eB : SorgenfreyUnitInterval ≃ₜ ↥B :=
      realIcoHomeomorph x.1.toReal 1 hx0 hx1 le_rfl
    let e : ↥A ≃ₜ ↥Aᶜ := eA.symm.trans (eB.trans (Homeomorph.setCongr hB_eq))
    refine ⟨swapClopenHomeomorph hA_clopen e, ?_⟩
    rw [swapClopenHomeomorph_apply_notMem hA_clopen e hxA]
    have hsymm : e.symm ⟨x, hxA⟩ = eA ⊥ := by
      dsimp [e]
      have h1 : (Homeomorph.setCongr hB_eq).symm ⟨x, hxA⟩ = ⟨x, hxB⟩ := rfl
      rw [h1]
      have h2 : eB ⊥ = ⟨x, hxB⟩ := by
        apply Subtype.ext
        apply Subtype.ext
        ext
        exact toReal_realIcoHomeomorph_bot x.1.toReal 1 hx0 hx1 le_rfl
      rw [← h2, eB.symm_apply_apply]
    rw [hsymm]
    apply Subtype.ext
    ext
    exact toReal_realIcoHomeomorph_bot 0 x.1.toReal le_rfl hpos hx1.le

/-- The Sorgenfrey unit interval $[0, 1[_{\mathrm{Sorgenfrey}}$ is topologically homogeneous. -/
theorem isTopologicallyHomogeneous : IsTopologicallyHomogeneous SorgenfreyUnitInterval :=
  ⟨fun x y ↦ by
    obtain ⟨hx, hhx⟩ := exists_homeomorph_apply_eq_bot x
    obtain ⟨hy, hhy⟩ := exists_homeomorph_apply_eq_bot y
    refine ⟨hx.trans hy.symm, ?_⟩
    simp [hhx, ← hhy]⟩

end SorgenfreyUnitInterval

private lemma glueOpenPartition_apply {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : ι → Set X} {B : ι → Set Y}
    (idxX : X → ι) (hmemX : ∀ x, x ∈ A (idxX x))
    (e : ∀ i, ↥(A i) ≃ₜ ↥(B i)) {i : ι} {x : X} (hx : x ∈ A i) (hidx : idxX x = i) :
    (e (idxX x) ⟨x, hmemX x⟩).1 = (e i ⟨x, hx⟩).1 := by
  subst hidx
  rfl

private lemma continuous_glueOpenPartition {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : ι → Set X} {B : ι → Set Y}
    (hA : ∀ i, IsOpen (A i))
    (idxX : X → ι) (hmemX : ∀ x, x ∈ A (idxX x)) (huniqX : ∀ i, ∀ x ∈ A i, idxX x = i)
    (e : ∀ i, ↥(A i) ≃ₜ ↥(B i)) :
    Continuous (fun x : X ↦ (e (idxX x) ⟨x, hmemX x⟩).1) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hxU
  set i := idxX x
  have hx : x ∈ A i := hmemX x
  change (e i ⟨x, hx⟩).1 ∈ U at hxU
  let W : Set ↥(A i) := e i ⁻¹' (Subtype.val ⁻¹' U)
  have hWo : IsOpen W := (hU.preimage continuous_subtype_val).preimage (e i).continuous
  refine ⟨Subtype.val '' W, ?_, (hA i).isOpenMap_subtype_val W hWo, ⟨⟨x, hx⟩, hxU, rfl⟩⟩
  rintro _ ⟨⟨x', hx'⟩, hx'W, rfl⟩
  change (e (idxX x') ⟨x', hmemX x'⟩).1 ∈ U
  rw [glueOpenPartition_apply idxX hmemX e hx' (huniqX i x' hx')]
  exact hx'W

/-- Glue a family of homeomorphisms $e_i \colon A_i \simeq_t B_i$ across partitions of $X$ and $Y$
into pairwise-disjoint open sets indexed by `idxX : X → ι` and `idxY : Y → ι`. -/
private noncomputable def glueOpenPartitionHomeomorph {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : ι → Set X} {B : ι → Set Y}
    (hA : ∀ i, IsOpen (A i)) (hB : ∀ i, IsOpen (B i))
    (idxX : X → ι) (hmemX : ∀ x, x ∈ A (idxX x)) (huniqX : ∀ i, ∀ x ∈ A i, idxX x = i)
    (idxY : Y → ι) (hmemY : ∀ y, y ∈ B (idxY y)) (huniqY : ∀ i, ∀ y ∈ B i, idxY y = i)
    (e : ∀ i, ↥(A i) ≃ₜ ↥(B i)) : X ≃ₜ Y where
  toFun x := (e (idxX x) ⟨x, hmemX x⟩).1
  invFun y := ((e (idxY y)).symm ⟨y, hmemY y⟩).1
  left_inv x := by
    dsimp
    set i := idxX x
    have hy : (e i ⟨x, hmemX x⟩).1 ∈ B i := (e i ⟨x, hmemX x⟩).2
    rw [glueOpenPartition_apply idxY hmemY (fun j ↦ (e j).symm) hy (huniqY i _ hy)]
    exact congrArg Subtype.val ((e i).symm_apply_apply ⟨x, hmemX x⟩)
  right_inv y := by
    dsimp
    set i := idxY y
    have hx : ((e i).symm ⟨y, hmemY y⟩).1 ∈ A i := ((e i).symm ⟨y, hmemY y⟩).2
    rw [glueOpenPartition_apply idxX hmemX e hx (huniqX i _ hx)]
    exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hmemY y⟩)
  continuous_toFun := continuous_glueOpenPartition hA idxX hmemX huniqX e
  continuous_invFun :=
    continuous_glueOpenPartition hB idxY hmemY huniqY (fun i ↦ (e i).symm)

private noncomputable def sorgenfreyUnitPiece (k : ℕ) : Set SorgenfreyUnitInterval :=
  SorgenfreyUnitInterval.realIco ((k : ℝ) / ((k : ℝ) + 1)) (((k : ℝ) + 1) / ((k : ℝ) + 2))

private noncomputable def sorgenfreyUnitIdx (y : SorgenfreyUnitInterval) : ℕ :=
  ⌊y.1.toReal / (1 - y.1.toReal)⌋₊

private lemma mem_sorgenfreyUnitPiece_iff (k : ℕ) (y : SorgenfreyUnitInterval) :
    y ∈ sorgenfreyUnitPiece k ↔ sorgenfreyUnitIdx y = k := by
  have hy0 : 0 ≤ y.1.toReal := y.2.1
  have hy1 : y.1.toReal < 1 := y.2.2
  have h1y : 0 < 1 - y.1.toReal := sub_pos.mpr hy1
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  dsimp [sorgenfreyUnitPiece, SorgenfreyUnitInterval.realIco, sorgenfreyUnitIdx]
  rw [Nat.floor_eq_iff (div_nonneg hy0 h1y.le), div_le_iff₀ hk1, lt_div_iff₀ hk2,
    le_div_iff₀ h1y, div_lt_iff₀ h1y]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- The Sorgenfrey line $\mathbb{S}$ is homeomorphic to the Sorgenfrey half-open unit interval
$[0, 1[_{\mathrm{Sorgenfrey}}$ (Section 2, p. 3: *"Since the Sorgenfrey line is homeomorphic to
$[0, 1[$ with the subspace topology..."*). -/
noncomputable def sorgenfreyLineHomeomorphUnitInterval :
    SorgenfreyLine ≃ₜ SorgenfreyUnitInterval := by
  let A : ℤ → Set SorgenfreyLine := fun n ↦
    Set.Ico (SorgenfreyLine.ofReal (n : ℝ)) (SorgenfreyLine.ofReal ((n : ℝ) + 1))
  let B : ℤ → Set SorgenfreyUnitInterval := fun n ↦
    sorgenfreyUnitPiece (Equiv.intEquivNat n)
  have hA : ∀ n : ℤ, IsOpen (A n) := fun n ↦ SorgenfreyLine.isOpen_Ico _ _
  have hB : ∀ n : ℤ, IsOpen (B n) := fun n ↦
    (SorgenfreyUnitInterval.isClopen_realIco _ _).isOpen
  let idxX : SorgenfreyLine → ℤ := fun x ↦ ⌊x.toReal⌋
  have hmemX : ∀ x : SorgenfreyLine, x ∈ A (idxX x) := fun x ↦
    ⟨Int.floor_le x.toReal, Int.lt_floor_add_one x.toReal⟩
  have huniqX : ∀ n : ℤ, ∀ x ∈ A n, idxX x = n := fun n x hx ↦
    Int.floor_eq_iff.mpr hx
  let idxY : SorgenfreyUnitInterval → ℤ := fun y ↦
    Equiv.intEquivNat.symm (sorgenfreyUnitIdx y)
  have hmemY : ∀ y : SorgenfreyUnitInterval, y ∈ B (idxY y) := fun y ↦ by
    dsimp [B, idxY]
    rw [Equiv.apply_symm_apply, mem_sorgenfreyUnitPiece_iff]
  have huniqY : ∀ n : ℤ, ∀ y ∈ B n, idxY y = n := fun n y hy ↦ by
    dsimp [B, idxY] at hy ⊢
    rw [mem_sorgenfreyUnitPiece_iff] at hy
    rw [hy, Equiv.symm_apply_apply]
  refine glueOpenPartitionHomeomorph hA hB idxX hmemX huniqX idxY hmemY huniqY (fun n ↦ ?_)
  let k : ℕ := Equiv.intEquivNat n
  have hn : (n : ℝ) < (n : ℝ) + 1 := lt_add_one (n : ℝ)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
  have hkle : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hklt : (k : ℝ) / ((k : ℝ) + 1) < ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact (SorgenfreyLine.icoHomeomorphUnitInterval (n : ℝ) ((n : ℝ) + 1) hn).symm.trans
    (SorgenfreyUnitInterval.realIcoHomeomorph
      ((k : ℝ) / ((k : ℝ) + 1)) (((k : ℝ) + 1) / ((k : ℝ) + 2)) hk0 hklt hkle)

/-! ### 4. Clopen-Annulus Gluing & Homogeneity of $\mathcal{S}_c(\mathbb{A})$ and
$\mathcal{S}_c(\mathbb{S})$ -/

private lemma annulus_mem_of_find {X : Type*} {V : ℕ → Set X}
    (hV0 : V 0 = Set.univ) {x : X} [DecidablePred fun m : ℕ ↦ x ∉ V (m + 1)]
    (hex : ∃ m : ℕ, x ∉ V (m + 1)) :
    x ∈ V (Nat.find hex) \ V (Nat.find hex + 1) := by
  refine ⟨?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | k
  · rw [hV0]
    exact mem_univ x
  · have hlt : k < Nat.find hex := by omega
    exact not_not.mp (Nat.find_min hex hlt)

private lemma annulus_find_eq {X : Type*} {V : ℕ → Set X}
    (hVanti : Antitone V) {x : X} {n : ℕ} (hx : x ∈ V n \ V (n + 1))
    [DecidablePred fun m : ℕ ↦ x ∉ V (m + 1)] (hex : ∃ m : ℕ, x ∉ V (m + 1)) :
    Nat.find hex = n := by
  apply le_antisymm (Nat.find_min' hex hx.2)
  by_contra hlt
  rw [not_le] at hlt
  have hle : Nat.find hex + 1 ≤ n := hlt
  exact Nat.find_spec hex (hVanti hle hx.1)

private noncomputable def annulusGlueFun {X : Type*} [TopologicalSpace X]
    (V W : ℕ → Set X) (hV0 : V 0 = Set.univ) (p₀ : X)
    (g : ∀ m : ℕ, ↥(V m \ V (m + 1)) ≃ₜ ↥(W m \ W (m + 1))) (x : X) : X := by
  classical
  exact if hex : ∃ m : ℕ, x ∉ V (m + 1) then
    (g (Nat.find hex) ⟨x, annulus_mem_of_find hV0 hex⟩).1
  else
    p₀

private lemma annulusGlueFun_of_forall_mem {X : Type*} [TopologicalSpace X]
    (V W : ℕ → Set X) (hV0 : V 0 = Set.univ) (p₀ : X)
    (g : ∀ m : ℕ, ↥(V m \ V (m + 1)) ≃ₜ ↥(W m \ W (m + 1)))
    {x : X} (hx : ∀ m : ℕ, x ∈ V m) :
    annulusGlueFun V W hV0 p₀ g x = p₀ := by
  have hnot : ¬ ∃ m : ℕ, x ∉ V (m + 1) := by
    rintro ⟨m, hm⟩
    exact hm (hx (m + 1))
  simp [annulusGlueFun, hnot]

private lemma annulusGlueFun_of_mem_sdiff {X : Type*} [TopologicalSpace X]
    (V W : ℕ → Set X) (hV0 : V 0 = Set.univ) (hVanti : Antitone V) (p₀ : X)
    (g : ∀ m : ℕ, ↥(V m \ V (m + 1)) ≃ₜ ↥(W m \ W (m + 1)))
    {n : ℕ} {x : X} (hx : x ∈ V n \ V (n + 1)) :
    annulusGlueFun V W hV0 p₀ g x = (g n ⟨x, hx⟩).1 := by
  classical
  have hex : ∃ m : ℕ, x ∉ V (m + 1) := ⟨n, hx.2⟩
  have hfind : Nat.find hex = n := annulus_find_eq hVanti hx hex
  have haux : ∀ (m : ℕ) (hm : x ∈ V m \ V (m + 1)) (hmn : m = n),
      (g m ⟨x, hm⟩).1 = (g n ⟨x, hx⟩).1 := by
    rintro m hm rfl
    rfl
  have hdef : annulusGlueFun V W hV0 p₀ g x =
      (g (Nat.find hex) ⟨x, annulus_mem_of_find hV0 hex⟩).1 := by
    simp [annulusGlueFun, hex]
  rw [hdef]
  exact haux (Nat.find hex) (annulus_mem_of_find hV0 hex) hfind

private lemma annulusGlueFun_left_inv {X : Type*} [TopologicalSpace X]
    (V W : ℕ → Set X) (hV0 : V 0 = Set.univ) (hW0 : W 0 = Set.univ)
    (hVanti : Antitone V) (hWanti : Antitone W)
    (p₀ : X) (hpW : ∀ m, p₀ ∈ W m) (hVinter : ∀ x : X, (∀ m, x ∈ V m) → x = p₀)
    (g : ∀ m : ℕ, ↥(V m \ V (m + 1)) ≃ₜ ↥(W m \ W (m + 1))) (x : X) :
    annulusGlueFun W V hW0 p₀ (fun m ↦ (g m).symm)
      (annulusGlueFun V W hV0 p₀ g x) = x := by
  classical
  by_cases hex : ∃ m : ℕ, x ∉ V (m + 1)
  · let n := Nat.find hex
    have hx : x ∈ V n \ V (n + 1) := annulus_mem_of_find hV0 hex
    rw [annulusGlueFun_of_mem_sdiff V W hV0 hVanti p₀ g hx]
    have hy : (g n ⟨x, hx⟩).1 ∈ W n \ W (n + 1) := (g n ⟨x, hx⟩).2
    rw [annulusGlueFun_of_mem_sdiff W V hW0 hWanti p₀ (fun m ↦ (g m).symm) hy]
    exact congrArg Subtype.val ((g n).symm_apply_apply ⟨x, hx⟩)
  · have hall : ∀ m : ℕ, x ∈ V m := by
      intro m
      rcases m with _ | m
      · rw [hV0]; exact mem_univ x
      · exact not_not.mp fun h ↦ hex ⟨m, h⟩
    have hxp : x = p₀ := hVinter x hall
    subst hxp
    rw [annulusGlueFun_of_forall_mem V W hV0 x g hall,
      annulusGlueFun_of_forall_mem W V hW0 x (fun m ↦ (g m).symm) hpW]

private lemma continuous_annulusGlueFun {X : Type*} [TopologicalSpace X]
    (V W : ℕ → Set X) (hV0 : V 0 = Set.univ) (hVanti : Antitone V) (hWanti : Antitone W)
    (hVclopen : ∀ m, IsClopen (V m)) (p₀ : X)
    (hWnhds : ∀ U : Set X, IsOpen U → p₀ ∈ U → ∃ m, W m ⊆ U)
    (g : ∀ m : ℕ, ↥(V m \ V (m + 1)) ≃ₜ ↥(W m \ W (m + 1))) :
    Continuous (annulusGlueFun V W hV0 p₀ g) := by
  classical
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hxU
  change annulusGlueFun V W hV0 p₀ g x ∈ U at hxU
  by_cases hex : ∃ m : ℕ, x ∉ V (m + 1)
  · let n := Nat.find hex
    have hx : x ∈ V n \ V (n + 1) := annulus_mem_of_find hV0 hex
    rw [annulusGlueFun_of_mem_sdiff V W hV0 hVanti p₀ g hx] at hxU
    have hAn_open : IsOpen (V n \ V (n + 1)) :=
      (hVclopen n).isOpen.sdiff (hVclopen (n + 1)).isClosed
    let O : Set ↥(V n \ V (n + 1)) := (g n) ⁻¹' (Subtype.val ⁻¹' U)
    have hOo : IsOpen O := (hU.preimage continuous_subtype_val).preimage (g n).continuous
    refine ⟨Subtype.val '' O, ?_, hAn_open.isOpenMap_subtype_val O hOo, ⟨⟨x, hx⟩, hxU, rfl⟩⟩
    rintro _ ⟨⟨y, hy⟩, hyO, rfl⟩
    change annulusGlueFun V W hV0 p₀ g y ∈ U
    rw [annulusGlueFun_of_mem_sdiff V W hV0 hVanti p₀ g hy]
    exact hyO
  · have hall : ∀ m : ℕ, x ∈ V m := by
      intro m
      rcases m with _ | m
      · rw [hV0]; exact mem_univ x
      · exact not_not.mp fun h ↦ hex ⟨m, h⟩
    rw [annulusGlueFun_of_forall_mem V W hV0 p₀ g hall] at hxU
    obtain ⟨N, hWN⟩ := hWnhds U hU hxU
    refine ⟨V N, ?_, (hVclopen N).isOpen, hall N⟩
    intro y hyVN
    change annulusGlueFun V W hV0 p₀ g y ∈ U
    by_cases hey : ∃ m : ℕ, y ∉ V (m + 1)
    · let n := Nat.find hey
      have hy : y ∈ V n \ V (n + 1) := annulus_mem_of_find hV0 hey
      rw [annulusGlueFun_of_mem_sdiff V W hV0 hVanti p₀ g hy]
      have hNn : N ≤ n := by
        by_contra hlt
        rw [not_le] at hlt
        have hle : n + 1 ≤ N := hlt
        exact hy.2 (hVanti hle hyVN)
      exact hWN (hWanti hNn (g n ⟨y, hy⟩).2.1)
    · have hally : ∀ m : ℕ, y ∈ V m := by
        intro m
        rcases m with _ | m
        · rw [hV0]; exact mem_univ y
        · exact not_not.mp fun h ↦ hey ⟨m, h⟩
      rw [annulusGlueFun_of_forall_mem V W hV0 p₀ g hally]
      exact hxU

/-- Gluing homeomorphisms $g_m \colon V_m \setminus V_{m+1} \simeq_t W_m \setminus W_{m+1}$ on
decreasing clopen neighborhood bases $\{V_m\}$ and $\{W_m\}$ of $p_0 \in X$ together with
$p_0 \mapsto p_0$ yields a self-homeomorphism $\overline{g} \colon X \simeq_t X$
(Section 2, proof of Proposition 2.1, p. 3). -/
private noncomputable def annulusGlueHomeomorph {X : Type*} [TopologicalSpace X]
    (V W : ℕ → Set X) (hV0 : V 0 = Set.univ) (hW0 : W 0 = Set.univ)
    (hVanti : Antitone V) (hWanti : Antitone W)
    (hVclopen : ∀ m, IsClopen (V m)) (hWclopen : ∀ m, IsClopen (W m))
    (p₀ : X) (hpV : ∀ m, p₀ ∈ V m) (hpW : ∀ m, p₀ ∈ W m)
    (hVnhds : ∀ U : Set X, IsOpen U → p₀ ∈ U → ∃ m, V m ⊆ U)
    (hWnhds : ∀ U : Set X, IsOpen U → p₀ ∈ U → ∃ m, W m ⊆ U)
    (hVinter : ∀ x : X, (∀ m, x ∈ V m) → x = p₀)
    (hWinter : ∀ x : X, (∀ m, x ∈ W m) → x = p₀)
    (g : ∀ m : ℕ, ↥(V m \ V (m + 1)) ≃ₜ ↥(W m \ W (m + 1))) : X ≃ₜ X where
  toFun := annulusGlueFun V W hV0 p₀ g
  invFun := annulusGlueFun W V hW0 p₀ (fun m ↦ (g m).symm)
  left_inv := annulusGlueFun_left_inv V W hV0 hW0 hVanti hWanti p₀ hpW hVinter g
  right_inv := annulusGlueFun_left_inv W V hW0 hV0 hWanti hVanti p₀ hpV hWinter
    (fun m ↦ (g m).symm)
  continuous_toFun :=
    continuous_annulusGlueFun V W hV0 hVanti hWanti hVclopen p₀ hWnhds g
  continuous_invFun :=
    continuous_annulusGlueFun W V hW0 hWanti hVanti hWclopen p₀ hVnhds
      (fun m ↦ (g m).symm)

/-! ### 5. Decreasing Enumeration of Nontrivial Convergent Sequences to $\bot$ -/

private noncomputable def nextMax {X : Type*} [LinearOrder X] [OrderBot X] (A : Set X) : X := by
  classical
  exact if h : ∃ m ∈ A, ∀ y ∈ A, y ≤ m then h.choose else ⊥

private noncomputable def remSeq {X : Type*} [LinearOrder X] [OrderBot X]
    (S : Set X) : ℕ → Set X
  | 0 => S \ {⊥}
  | n + 1 => remSeq S n \ {nextMax (remSeq S n)}

private noncomputable def decSeq {X : Type*} [LinearOrder X] [OrderBot X]
    (S : Set X) (n : ℕ) : X :=
  nextMax (remSeq S n)

private lemma exists_max_of_subset_sdiff_bot {X : Type*}
    [LinearOrder X] [OrderBot X] [TopologicalSpace X]
    (hIio : ∀ p : X, IsOpen (Set.Iio p)) {S : Set X} (hS : IsNontrivialConvSeqTo S ⊥)
    {A : Set X} (hAS : A ⊆ S \ {⊥}) (hAne : A.Nonempty) :
    ∃ m ∈ A, ∀ y ∈ A, y ≤ m := by
  obtain ⟨p, hpA⟩ := hAne
  have hpS : p ∈ S \ {⊥} := hAS hpA
  have hp_pos : (⊥ : X) < p := bot_lt_iff_ne_bot.mpr hpS.2
  have hfinS : (S \ Set.Iio p).Finite :=
    (isNontrivialConvSeqTo_iff.mp hS).2.2.2 (Set.Iio p) (hIio p) hp_pos
  let F : Set X := {y ∈ A | p ≤ y}
  have hFsub : F ⊆ S \ Set.Iio p := fun y hy ↦ ⟨(hAS hy.1).1, not_lt.mpr hy.2⟩
  have hFfin : F.Finite := hfinS.subset hFsub
  have hFne : hFfin.toFinset.Nonempty := ⟨p, hFfin.mem_toFinset.mpr ⟨hpA, le_rfl⟩⟩
  let m := hFfin.toFinset.max' hFne
  have hmF : m ∈ F := hFfin.mem_toFinset.mp (Finset.max'_mem hFfin.toFinset hFne)
  refine ⟨m, hmF.1, fun y hyA ↦ ?_⟩
  by_cases hpy : p ≤ y
  · exact Finset.le_max' hFfin.toFinset y (hFfin.mem_toFinset.mpr ⟨hyA, hpy⟩)
  · exact (lt_of_not_ge hpy).le.trans hmF.2

private lemma remSeq_subset {X : Type*} [LinearOrder X] [OrderBot X]
    (S : Set X) (n : ℕ) : remSeq S n ⊆ S \ {⊥} := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact sdiff_subset.trans ih

private lemma remSeq_infinite {X : Type*} [LinearOrder X] [OrderBot X] [TopologicalSpace X]
    {S : Set X} (hS : IsNontrivialConvSeqTo S ⊥) (n : ℕ) :
    (remSeq S n).Infinite := by
  induction n with
  | zero => exact (isNontrivialConvSeqTo_iff.mp hS).2.1.sdiff (finite_singleton ⊥)
  | succ n ih => exact ih.sdiff (finite_singleton _)

private lemma decSeq_mem_and_le {X : Type*}
    [LinearOrder X] [OrderBot X] [TopologicalSpace X]
    (hIio : ∀ p : X, IsOpen (Set.Iio p)) {S : Set X} (hS : IsNontrivialConvSeqTo S ⊥)
    (n : ℕ) :
    decSeq S n ∈ remSeq S n ∧ ∀ y ∈ remSeq S n, y ≤ decSeq S n := by
  have hex : ∃ m ∈ remSeq S n, ∀ y ∈ remSeq S n, y ≤ m :=
    exists_max_of_subset_sdiff_bot hIio hS (remSeq_subset S n) (remSeq_infinite hS n).nonempty
  have hdef : decSeq S n = hex.choose := by
    simp [decSeq, nextMax, hex]
  rw [hdef]
  exact hex.choose_spec

/-- Every nontrivial convergent sequence $S$ converging to $\bot$ in a linear order with open
lower rays `Set.Iio p` can be written as $S = \{\bot\} \cup \{z_m : m \in \mathbb{N}\}$ for a
strictly decreasing sequence $z_0 > z_1 > z_2 > \cdots > \bot$
(Section 2, proof of Proposition 2.1, p. 3). -/
private theorem exists_strictAnti_eq_insert_range {X : Type*}
    [LinearOrder X] [OrderBot X] [TopologicalSpace X]
    (hIio : ∀ p : X, IsOpen (Set.Iio p)) {S : Set X} (hS : IsNontrivialConvSeqTo S ⊥) :
    ∃ z : ℕ → X, StrictAnti z ∧ (∀ m, ⊥ < z m) ∧ (∀ m, z m ∈ S) ∧
      S = insert ⊥ (Set.range z) := by
  refine ⟨decSeq S, ?_, ?_, ?_, ?_⟩
  · refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    have hn := decSeq_mem_and_le hIio hS n
    have hn1 := (decSeq_mem_and_le hIio hS (n + 1)).1
    change decSeq S (n + 1) ∈ remSeq S n \ {decSeq S n} at hn1
    exact lt_of_le_of_ne (hn.2 _ hn1.1) hn1.2
  · intro m
    have hm := remSeq_subset S m (decSeq_mem_and_le hIio hS m).1
    exact bot_lt_iff_ne_bot.mpr hm.2
  · intro m
    exact (remSeq_subset S m (decSeq_mem_and_le hIio hS m).1).1
  · have hstrict : StrictAnti (decSeq S) := by
      refine strictAnti_nat_of_succ_lt fun n ↦ ?_
      have hn := decSeq_mem_and_le hIio hS n
      have hn1 := (decSeq_mem_and_le hIio hS (n + 1)).1
      change decSeq S (n + 1) ∈ remSeq S n \ {decSeq S n} at hn1
      exact lt_of_le_of_ne (hn.2 _ hn1.1) hn1.2
    ext y
    simp only [mem_insert_iff, mem_range]
    constructor
    · intro hyS
      by_cases hybot : y = ⊥
      · exact Or.inl hybot
      · right
        by_contra hnot
        have hy_rem : ∀ n : ℕ, y ∈ remSeq S n := by
          intro n
          induction n with
          | zero => exact ⟨hyS, hybot⟩
          | succ n ih => exact ⟨ih, fun h ↦ hnot ⟨n, h.symm⟩⟩
        have hrange_sub : Set.range (decSeq S) ⊆ S \ Set.Iio y := by
          rintro _ ⟨n, rfl⟩
          have hmemS := (remSeq_subset S n (decSeq_mem_and_le hIio hS n).1).1
          have hley := (decSeq_mem_and_le hIio hS n).2 y (hy_rem n)
          exact ⟨hmemS, not_lt.mpr hley⟩
        have hy_pos : (⊥ : X) < y := bot_lt_iff_ne_bot.mpr hybot
        have hfin : (S \ Set.Iio y).Finite :=
          (isNontrivialConvSeqTo_iff.mp hS).2.2.2 (Set.Iio y) (hIio y) hy_pos
        exact Set.infinite_range_of_injective hstrict.injective (hfin.subset hrange_sub)
    · rintro (rfl | ⟨n, rfl⟩)
      · exact (isNontrivialConvSeqTo_iff.mp hS).2.2.1
      · exact (remSeq_subset S n (decSeq_mem_and_le hIio hS n).1).1

/-- Master transitivity theorem for $\mathcal{S}_c(X)$ on a homogeneous linearly ordered space $X$
with bottom element $\bot$ and clopen annuli homeomorphic to $X$. -/
private theorem exists_homeomorph_image_eq_of_clopen_annuli {X : Type*}
    [LinearOrder X] [OrderBot X] [TopologicalSpace X]
    (hHom : IsTopologicallyHomogeneous X)
    (hIio : ∀ p : X, IsOpen (Set.Iio p))
    (hbot_nhds : ∀ U : Set X, IsOpen U → (⊥ : X) ∈ U → ∃ q : X, ⊥ < q ∧ Set.Iio q ⊆ U)
    (hann : ∀ z : ℕ → X, StrictAnti z → (∀ m, ⊥ < z m) →
      ∃ V : ℕ → Set X, V 0 = Set.univ ∧ Antitone V ∧ (∀ m, IsClopen (V m)) ∧
        (∀ m, ⊥ ∈ V m) ∧ (∀ m, V (m + 1) ⊆ Set.Iio (z m)) ∧
        (∀ m, z m ∈ V m \ V (m + 1)) ∧
        (∀ m, Nonempty (↥(V m \ V (m + 1)) ≃ₜ X)))
    (S T : NontrivialConvSeqHyperspace X) :
    ∃ h : X ≃ₜ X, h '' (S : Set X) = (T : Set X) := by
  have hSprop : IsNontrivialConvSeq (S : Set X) := mem_nontrivialConvSeqs_iff.mp S.property
  have hTprop : IsNontrivialConvSeq (T : Set X) := mem_nontrivialConvSeqs_iff.mp T.property
  rw [isNontrivialConvSeq_def] at hSprop hTprop
  obtain ⟨x, hx⟩ := hSprop
  obtain ⟨y, hy⟩ := hTprop
  obtain ⟨fx, hfx⟩ := hHom.exists_homeomorph_apply_eq x ⊥
  obtain ⟨fy, hfy⟩ := hHom.exists_homeomorph_apply_eq y ⊥
  have hS' : IsNontrivialConvSeqTo (fx '' (S : Set X)) ⊥ :=
    hfx ▸ hx.image_homeomorph fx
  have hT' : IsNontrivialConvSeqTo (fy '' (T : Set X)) ⊥ :=
    hfy ▸ hy.image_homeomorph fy
  obtain ⟨z, hz_anti, hz_pos, hz_mem, hS'_eq⟩ := exists_strictAnti_eq_insert_range hIio hS'
  obtain ⟨w, hw_anti, hw_pos, hw_mem, hT'_eq⟩ := exists_strictAnti_eq_insert_range hIio hT'
  obtain ⟨V, hV0, hVanti, hVclopen, hpV, hVsub, hzV, heV⟩ := hann z hz_anti hz_pos
  obtain ⟨W, hW0, hWanti, hWclopen, hpW, hWsub, hwW, heW⟩ := hann w hw_anti hw_pos
  have hnhds_of : ∀ {A : Set X} (hA : IsNontrivialConvSeqTo A ⊥)
      (u : ℕ → X) (hu_anti : StrictAnti u) (hu_mem : ∀ m, u m ∈ A)
      (U_seq : ℕ → Set X) (hU_sub : ∀ m, U_seq (m + 1) ⊆ Set.Iio (u m)),
      ∀ U : Set X, IsOpen U → (⊥ : X) ∈ U → ∃ m, U_seq m ⊆ U := by
    intro A hA u hu_anti hu_mem U_seq hU_sub U hU hbotU
    obtain ⟨q, hq_pos, hqU⟩ := hbot_nhds U hU hbotU
    have hfin : (A \ Set.Iio q).Finite :=
      (isNontrivialConvSeqTo_iff.mp hA).2.2.2 (Set.Iio q) (hIio q) hq_pos
    have hinf : (Set.range u).Infinite := Set.infinite_range_of_injective hu_anti.injective
    have hnot_sub : ¬ Set.range u ⊆ A \ Set.Iio q := fun h ↦ hinf (hfin.subset h)
    rw [not_subset] at hnot_sub
    obtain ⟨_, ⟨m, rfl⟩, hnot_mem⟩ := hnot_sub
    have hum_lt : u m < q := by
      by_contra hge
      exact hnot_mem ⟨hu_mem m, hge⟩
    refine ⟨m + 1, (hU_sub m).trans ((Set.Iio_subset_Iio hum_lt.le).trans hqU)⟩
  have hVnhds := hnhds_of hS' z hz_anti hz_mem V hVsub
  have hWnhds := hnhds_of hT' w hw_anti hw_mem W hWsub
  have hinter_of : ∀ (U_seq : ℕ → Set X)
      (hU_nhds : ∀ U : Set X, IsOpen U → (⊥ : X) ∈ U → ∃ m, U_seq m ⊆ U),
      ∀ p : X, (∀ m, p ∈ U_seq m) → p = ⊥ := by
    intro U_seq hU_nhds p hp
    by_contra hpne
    have hpos : (⊥ : X) < p := bot_lt_iff_ne_bot.mpr hpne
    obtain ⟨m, hm⟩ := hU_nhds (Set.Iio p) (hIio p) hpos
    exact lt_irrefl p (hm (hp m))
  have hVinter := hinter_of V hVnhds
  have hWinter := hinter_of W hWnhds
  have hg_exists : ∀ m : ℕ, ∃ gm : ↥(V m \ V (m + 1)) ≃ₜ ↥(W m \ W (m + 1)),
      gm ⟨z m, hzV m⟩ = ⟨w m, hwW m⟩ := by
    intro m
    obtain ⟨eVm⟩ := heV m
    obtain ⟨eWm⟩ := heW m
    obtain ⟨fm, hfm⟩ := hHom.exists_homeomorph_apply_eq
      (eVm ⟨z m, hzV m⟩) (eWm ⟨w m, hwW m⟩)
    refine ⟨eVm.trans (fm.trans eWm.symm), ?_⟩
    simp [hfm]
  choose g hg using hg_exists
  let gBar : X ≃ₜ X := annulusGlueHomeomorph V W hV0 hW0 hVanti hWanti hVclopen hWclopen
    ⊥ hpV hpW hVnhds hWnhds hVinter hWinter g
  have hgBar_bot : gBar ⊥ = ⊥ :=
    annulusGlueFun_of_forall_mem V W hV0 ⊥ g hpV
  have hgBar_z : ∀ m : ℕ, gBar (z m) = w m := by
    intro m
    change annulusGlueFun V W hV0 ⊥ g (z m) = w m
    rw [annulusGlueFun_of_mem_sdiff V W hV0 hVanti ⊥ g (hzV m), hg m]
  have hgBar_img : gBar '' (fx '' (S : Set X)) = fy '' (T : Set X) := by
    rw [hS'_eq, hT'_eq, image_insert_eq, hgBar_bot, ← range_comp]
    have hcomp : gBar ∘ z = w := funext hgBar_z
    rw [hcomp]
  refine ⟨(fx.trans gBar).trans fy.symm, ?_⟩
  have himg : ((fx.trans gBar).trans fy.symm) '' (S : Set X) =
      fy.symm '' (gBar '' (fx '' (S : Set X))) := by
    rw [← image_comp, ← image_comp]
    rfl
  rw [himg, hgBar_img, ← image_comp]
  simp

/-! ### 6. Proposition 2.1, Proposition 2.2, Theorem 1.4, and Proposition 2.3 -/

section

open scoped DoubleArrow

private lemma DoubleArrow.exists_cut_of_lt {u v : DoubleArrow} (huv : u < v) :
    ∃ (r : Set.Icc (0 : ℝ) 1) (hr0 : (0 : ℝ) < (r : ℝ)) (hr1 : (r : ℝ) < 1),
      u ≤ DoubleArrow.lower r hr0 ∧ DoubleArrow.upper r hr1 ≤ v := by
  rw [DoubleArrow.lt_iff] at huv
  rcases huv with hlt | ⟨heq, hside⟩
  · have hlt' : (u.coord : ℝ) < (v.coord : ℝ) := hlt
    let r : Set.Icc (0 : ℝ) 1 :=
      ⟨((u.coord : ℝ) + (v.coord : ℝ)) / 2,
        by linarith [u.coord.2.1, v.coord.2.1],
        by linarith [u.coord.2.2, v.coord.2.2]⟩
    have hr0 : (0 : ℝ) < (r : ℝ) := by
      change (0 : ℝ) < ((u.coord : ℝ) + (v.coord : ℝ)) / 2
      linarith [u.coord.2.1, hlt']
    have hr1 : (r : ℝ) < 1 := by
      change ((u.coord : ℝ) + (v.coord : ℝ)) / 2 < 1
      linarith [v.coord.2.2, hlt']
    refine ⟨r, hr0, hr1, ?_, ?_⟩
    · rw [DoubleArrow.le_iff, DoubleArrow.coord_lower, ← Subtype.coe_lt_coe]
      left
      change (u.coord : ℝ) < ((u.coord : ℝ) + (v.coord : ℝ)) / 2
      linarith
    · rw [DoubleArrow.le_iff, DoubleArrow.coord_upper, ← Subtype.coe_lt_coe]
      left
      change ((u.coord : ℝ) + (v.coord : ℝ)) / 2 < (v.coord : ℝ)
      linarith
  · have hu_side : u.side = false := by
      cases h1 : u.side <;> cases h2 : v.side
      · rfl
      · rfl
      · rw [h1, h2] at hside
        exact (by decide : ¬ (true < false)) hside |>.elim
      · rw [h1, h2] at hside
        exact (by decide : ¬ (true < true)) hside |>.elim
    have hv_side : v.side = true := by
      cases h1 : u.side <;> cases h2 : v.side
      · rw [h1, h2] at hside
        exact (by decide : ¬ (false < false)) hside |>.elim
      · rfl
      · rw [h1, h2] at hside
        exact (by decide : ¬ (true < false)) hside |>.elim
      · rfl
    have hr0 : (0 : ℝ) < (u.coord : ℝ) :=
      DoubleArrow.coord_pos_of_side_eq_false u hu_side
    have hr1 : (u.coord : ℝ) < 1 := by
      rw [heq]
      exact DoubleArrow.coord_lt_one_of_side_eq_true v hv_side
    refine ⟨u.coord, hr0, hr1, ?_, ?_⟩
    · have hu_eq : u = DoubleArrow.lower u.coord hr0 := by
        ext <;> simp [hu_side]
      exact hu_eq.le
    · have hv_eq : DoubleArrow.upper u.coord hr1 = v := by
        ext <;> simp [heq, hv_side]
      exact hv_eq.le

/-- **Proposition 2.1** (`main.tex`, lines 145–155):
If $S, T \in \mathcal{S}_c(\mathbb{A})$, then there exists a self-homeomorphism
$h \colon \mathbb{A} \simeq_t \mathbb{A}$ such that $h '' S = T$. -/
theorem exists_homeomorph_doubleArrow_image_eq
    (S T : NontrivialConvSeqHyperspace DoubleArrow) :
    ∃ h : DoubleArrow ≃ₜ DoubleArrow, h '' (S : Set DoubleArrow) = (T : Set DoubleArrow) := by
  have hbot_lt_top : (⊥ : DoubleArrow) < (⊤ : DoubleArrow) := by
    rw [DoubleArrow.lt_iff, DoubleArrow.coord_bot, DoubleArrow.coord_top]
    left
    exact zero_lt_one
  refine exists_homeomorph_image_eq_of_clopen_annuli
    DoubleArrow.isTopologicallyHomogeneous
    (fun _ ↦ isOpen_Iio)
    (fun U hU hbotU ↦ by
      obtain ⟨q, hq, hqU⟩ :=
        exists_Ico_subset_of_mem_nhds (hU.mem_nhds hbotU) ⟨⊤, hbot_lt_top⟩
      rw [Ico_bot] at hqU
      exact ⟨q, hq, hqU⟩)
    (fun z hz_anti _ ↦ ?_) S T
  choose a ha0 ha1 hle_lower hupper_le using
    fun m : ℕ ↦ DoubleArrow.exists_cut_of_lt (hz_anti (Nat.lt_succ_self m))
  let V : ℕ → Set DoubleArrow := fun m ↦
    Nat.casesOn m Set.univ (fun k ↦ Set.Iic (DoubleArrow.lower (a k) (ha0 k)))
  have hV_step : ∀ k : ℕ, V (k + 2) ⊆ V (k + 1) := by
    intro k
    change Set.Iic (DoubleArrow.lower (a (k + 1)) (ha0 (k + 1))) ⊆
      Set.Iic (DoubleArrow.lower (a k) (ha0 k))
    refine Iic_subset_Iic.mpr ?_
    exact (DoubleArrow.lower_lt_upper (a (k + 1)) (ha0 (k + 1)) (ha1 (k + 1))).le.trans
      ((hupper_le (k + 1)).trans (hle_lower k))
  have hVanti : Antitone V := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    rcases m with _ | k
    · exact subset_univ _
    · exact hV_step k
  refine ⟨V, rfl, hVanti, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rcases m with _ | k
    · exact isClopen_univ
    · exact DoubleArrow.isClopen_Iic_lower (a k) (ha0 k)
  · intro m
    rcases m with _ | k
    · exact mem_univ ⊥
    · change (⊥ : DoubleArrow) ≤ DoubleArrow.lower (a k) (ha0 k)
      exact bot_le
  · intro m x hx
    change x ≤ DoubleArrow.lower (a m) (ha0 m) at hx
    exact lt_of_le_of_lt hx
      (lt_of_lt_of_le (DoubleArrow.lower_lt_upper (a m) (ha0 m) (ha1 m)) (hupper_le m))
  · intro m
    rcases m with _ | k
    · change z 0 ∈ Set.univ ∧ ¬ z 0 ≤ DoubleArrow.lower (a 0) (ha0 0)
      refine ⟨mem_univ (z 0), not_le.mpr ?_⟩
      exact lt_of_lt_of_le (DoubleArrow.lower_lt_upper (a 0) (ha0 0) (ha1 0)) (hupper_le 0)
    · change z (k + 1) ≤ DoubleArrow.lower (a k) (ha0 k) ∧
        ¬ z (k + 1) ≤ DoubleArrow.lower (a (k + 1)) (ha0 (k + 1))
      refine ⟨hle_lower k, not_le.mpr ?_⟩
      exact lt_of_lt_of_le
        (DoubleArrow.lower_lt_upper (a (k + 1)) (ha0 (k + 1)) (ha1 (k + 1)))
        (hupper_le (k + 1))
  · intro m
    rcases m with _ | k
    · have h0 : V 0 \ V 1 =
          Set.Icc (DoubleArrow.upper (a 0) (ha1 0)) (DoubleArrow.lower 1 zero_lt_one) := by
        change Set.univ \ Set.Iic (DoubleArrow.lower (a 0) (ha0 0)) = _
        rw [DoubleArrow.Iic_lower_eq_Iio_upper (a 0) (ha0 0) (ha1 0),
          DoubleArrow.lower_one, Icc_top]
        ext p
        simp
      exact ⟨(Homeomorph.setCongr h0).trans
        (DoubleArrow.iccUpperLowerHomeomorph (a 0) 1 (ha1 0) zero_lt_one (ha1 0)).symm⟩
    · have hlt_a : (a (k + 1) : ℝ) < (a k : ℝ) := by
        have hle : DoubleArrow.upper (a (k + 1)) (ha1 (k + 1)) ≤
            DoubleArrow.lower (a k) (ha0 k) :=
          (hupper_le (k + 1)).trans (hle_lower k)
        rw [DoubleArrow.le_iff, DoubleArrow.coord_upper, DoubleArrow.side_upper,
          DoubleArrow.coord_lower, DoubleArrow.side_lower] at hle
        rcases hle with hlt | ⟨_, hside⟩
        · exact hlt
        · exact (by decide : ¬ (true ≤ false)) hside |>.elim
      have hk : V (k + 1) \ V (k + 2) =
          Set.Icc (DoubleArrow.upper (a (k + 1)) (ha1 (k + 1)))
            (DoubleArrow.lower (a k) (ha0 k)) := by
        change Set.Iic (DoubleArrow.lower (a k) (ha0 k)) \
          Set.Iic (DoubleArrow.lower (a (k + 1)) (ha0 (k + 1))) = _
        rw [DoubleArrow.Iic_lower_eq_Iio_upper (a (k + 1)) (ha0 (k + 1)) (ha1 (k + 1))]
        ext p
        simp [and_comm]
      exact ⟨(Homeomorph.setCongr hk).trans
        (DoubleArrow.iccUpperLowerHomeomorph
          (a (k + 1)) (a k) (ha1 (k + 1)) (ha0 k) hlt_a).symm⟩

end

section

open scoped SorgenfreyUnitInterval

/-- **Proposition 2.2** for $[0, 1[_{\mathrm{Sorgenfrey}}$
(`main.tex`, lines 157–161):
If $S, T \in \mathcal{S}_c([0, 1[_{\mathrm{Sorgenfrey}})$, then there exists a self-homeomorphism
$h \colon [0, 1[_{\mathrm{Sorgenfrey}} \simeq_t [0, 1[_{\mathrm{Sorgenfrey}}$ such that
$h '' S = T$. -/
theorem exists_homeomorph_sorgenfreyUnitInterval_image_eq
    (S T : NontrivialConvSeqHyperspace SorgenfreyUnitInterval) :
    ∃ h : SorgenfreyUnitInterval ≃ₜ SorgenfreyUnitInterval,
      h '' (S : Set SorgenfreyUnitInterval) = (T : Set SorgenfreyUnitInterval) := by
  refine exists_homeomorph_image_eq_of_clopen_annuli
    SorgenfreyUnitInterval.isTopologicallyHomogeneous
    SorgenfreyUnitInterval.isOpen_Iio
    (fun U hU hbotU ↦ by
      rw [isOpen_induced_iff] at hU
      obtain ⟨U', hU'open, rfl⟩ := hU
      obtain ⟨b, hb0, hbU'⟩ :=
        SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hU'open _ hbotU
      rw [SorgenfreyUnitInterval.coe_bot, ← SorgenfreyLine.toReal_lt_toReal,
        SorgenfreyLine.toReal_ofReal] at hb0
      let r : ℝ := min b.toReal (1 / 2)
      have hr0 : 0 < r := lt_min hb0 (by norm_num)
      have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let q : SorgenfreyUnitInterval :=
        ⟨SorgenfreyLine.ofReal r,
          by rw [← SorgenfreyLine.toReal_le_toReal]; exact hr0.le,
          by rw [← SorgenfreyLine.toReal_lt_toReal]; exact hr1⟩
      have hq_pos : (⊥ : SorgenfreyUnitInterval) < q := by
        change (0 : ℝ) < r
        exact hr0
      refine ⟨q, hq_pos, fun x hx ↦ hbU' ?_⟩
      have hxr : x.1.toReal < r := hx
      exact ⟨x.2.1, SorgenfreyLine.toReal_lt_toReal.mp (lt_of_lt_of_le hxr (min_le_left _ _))⟩)
    (fun z hz_anti hz_pos ↦ ?_) S T
  let V : ℕ → Set SorgenfreyUnitInterval := fun m ↦
    Nat.casesOn m Set.univ (fun k ↦ SorgenfreyUnitInterval.realIco 0 (z k).1.toReal)
  have hVanti : Antitone V := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    rcases m with _ | k
    · exact subset_univ _
    · intro x hx
      have hlt : (z (k + 1)).1.toReal < (z k).1.toReal := hz_anti (Nat.lt_succ_self k)
      exact ⟨hx.1, hx.2.trans hlt⟩
  refine ⟨V, rfl, hVanti, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rcases m with _ | k
    · exact isClopen_univ
    · exact SorgenfreyUnitInterval.isClopen_realIco 0 (z k).1.toReal
  · intro m
    rcases m with _ | k
    · exact mem_univ ⊥
    · have hpos : 0 < (z k).1.toReal := hz_pos k
      exact ⟨le_rfl, hpos⟩
  · intro m x hx
    exact hx.2
  · intro m
    rcases m with _ | k
    · refine ⟨mem_univ (z 0), fun h ↦ lt_irrefl (z 0).1.toReal h.2⟩
    · have hlt : (z (k + 1)).1.toReal < (z k).1.toReal := hz_anti (Nat.lt_succ_self k)
      refine ⟨⟨(z (k + 1)).2.1, hlt⟩, fun h ↦ lt_irrefl _ h.2⟩
  · intro m
    rcases m with _ | k
    · have h0 : V 0 \ V 1 = SorgenfreyUnitInterval.realIco (z 0).1.toReal 1 := by
        ext x
        have hx0 : 0 ≤ x.1.toReal := x.2.1
        have hx1 : x.1.toReal < 1 := x.2.2
        change (x ∈ Set.univ ∧ ¬ (0 ≤ x.1.toReal ∧ x.1.toReal < (z 0).1.toReal)) ↔
          (z 0).1.toReal ≤ x.1.toReal ∧ x.1.toReal < 1
        rw [not_and, not_lt]
        exact ⟨fun h ↦ ⟨h.2 hx0, hx1⟩, fun h ↦ ⟨trivial, fun _ ↦ h.1⟩⟩
      exact ⟨(Homeomorph.setCongr h0).trans
        (SorgenfreyUnitInterval.realIcoHomeomorph
          (z 0).1.toReal 1 (z 0).2.1 (z 0).2.2 le_rfl).symm⟩
    · have hlt : (z (k + 1)).1.toReal < (z k).1.toReal := hz_anti (Nat.lt_succ_self k)
      have hk : V (k + 1) \ V (k + 2) =
          SorgenfreyUnitInterval.realIco (z (k + 1)).1.toReal (z k).1.toReal := by
        ext x
        have hx0 : 0 ≤ x.1.toReal := x.2.1
        change ((0 ≤ x.1.toReal ∧ x.1.toReal < (z k).1.toReal) ∧
          ¬ (0 ≤ x.1.toReal ∧ x.1.toReal < (z (k + 1)).1.toReal)) ↔
          (z (k + 1)).1.toReal ≤ x.1.toReal ∧ x.1.toReal < (z k).1.toReal
        rw [not_and, not_lt]
        exact ⟨fun h ↦ ⟨h.2 hx0, h.1.2⟩, fun h ↦ ⟨⟨hx0, h.2⟩, fun _ ↦ h.1⟩⟩
      exact ⟨(Homeomorph.setCongr hk).trans
        (SorgenfreyUnitInterval.realIcoHomeomorph
          (z (k + 1)).1.toReal (z k).1.toReal (z (k + 1)).2.1 hlt (z k).2.2.le).symm⟩

end

/-- **Proposition 2.2** for the Sorgenfrey line $\mathbb{S}$
(`main.tex`, lines 157–161):
If $S, T \in \mathcal{S}_c(\mathbb{S})$, then there exists a self-homeomorphism
$h \colon \mathbb{S} \simeq_t \mathbb{S}$ such that $h '' S = T$. -/
theorem exists_homeomorph_sorgenfreyLine_image_eq
    (S T : NontrivialConvSeqHyperspace SorgenfreyLine) :
    ∃ h : SorgenfreyLine ≃ₜ SorgenfreyLine,
      h '' (S : Set SorgenfreyLine) = (T : Set SorgenfreyLine) := by
  let e := sorgenfreyLineHomeomorphUnitInterval
  let S' := NontrivialConvSeqHyperspace.map e S
  let T' := NontrivialConvSeqHyperspace.map e T
  obtain ⟨h₀, hh₀⟩ := exists_homeomorph_sorgenfreyUnitInterval_image_eq S' T'
  refine ⟨(e.trans h₀).trans e.symm, ?_⟩
  have himg : ((e.trans h₀).trans e.symm) '' (S : Set SorgenfreyLine) =
      e.symm '' (h₀ '' (e '' (S : Set SorgenfreyLine))) := by
    rw [← image_comp, ← image_comp]
    rfl
  rw [NontrivialConvSeqHyperspace.coe_map, NontrivialConvSeqHyperspace.coe_map] at hh₀
  rw [himg, hh₀, ← image_comp]
  simp

/-- **Theorem 1.4** (`\label{main5}`, `main.tex`, lines 128–130 and
163–171):
The hyperspace $\mathcal{S}_c(\mathbb{A})$ of nontrivial convergent sequences of the double arrow
space $\mathbb{A}$ is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_nontrivialConvSeqHyperspace_doubleArrow :
    IsTopologicallyHomogeneous (NontrivialConvSeqHyperspace DoubleArrow) :=
  NontrivialConvSeqHyperspace.isTopologicallyHomogeneous_of_forall_exists_homeomorph
    exists_homeomorph_doubleArrow_image_eq

/-- **Proposition 2.3** for $[0, 1[_{\mathrm{Sorgenfrey}}$
(`\label{seqsor}`, `main.tex`, lines 175–177):
The hyperspace $\mathcal{S}_c([0, 1[_{\mathrm{Sorgenfrey}})$ of nontrivial convergent sequences of
$[0, 1[_{\mathrm{Sorgenfrey}}$ is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_nontrivialConvSeqHyperspace_sorgenfreyUnitInterval :
    IsTopologicallyHomogeneous (NontrivialConvSeqHyperspace SorgenfreyUnitInterval) :=
  NontrivialConvSeqHyperspace.isTopologicallyHomogeneous_of_forall_exists_homeomorph
    exists_homeomorph_sorgenfreyUnitInterval_image_eq

/-- **Proposition 2.3** (`\label{seqsor}`, `main.tex`,
lines 175–177):
The hyperspace $\mathcal{S}_c(\mathbb{S})$ of nontrivial convergent sequences of the Sorgenfrey
line $\mathbb{S}$ is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_nontrivialConvSeqHyperspace_sorgenfreyLine :
    IsTopologicallyHomogeneous (NontrivialConvSeqHyperspace SorgenfreyLine) :=
  NontrivialConvSeqHyperspace.isTopologicallyHomogeneous_of_forall_exists_homeomorph
    exists_homeomorph_sorgenfreyLine_image_eq

end Papers.arxiv_2404_13741

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.BrokenPolySpace
public import Papers.arxiv_2404_10159.ContinuumBDF


/-!
# Uniform Periodic Cube Mesh and Non-Vacuity Witnesses

Constructs the uniform $M \times M \times M$ periodic Cartesian cube partition
`uniformCubePartition` of $[0, 1]^3 \cong \mathbb{T}^3$ into congruent open cubes of edge
length $1 / M$, establishes its exact hyperrectangle representation, diameter $\sqrt{3} / M$,
mesh size, and unit aspect ratio, builds a continuous non-constant periodic $\mathbb{Q}_k$ hat
element (`periodicHatBrokenPoly`) for $k \ge 1$, and proves joint non-vacuity of the continuum
standing assumptions together with the periodic DG mesh and broken polynomial space under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `uniformCubePartition`, `cellOpen_uniformCubePartition_eq_openBox`,
  `cellDiam_uniformCubePartition`, `cellDiam_uniformCubePartition_le`,
  `meshSize_uniformCubePartition_eq`, `meshSize_uniformCubePartition_le`,
  `meshSize_uniformCubePartition_pos`, `hasBoundedAspectRatio_uniformCubePartition`.
- `periodicHatBrokenPoly`, `periodicHatBrokenPoly_facetJump_eq_zero`,
  `periodicHatBrokenPoly_nonconst`.
- `exists_nondegenerate_standing_and_mesh_witness`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Half-Space Geometry and Integer Indexing for Uniform Cube Grids -/

section UniformCubeHelpers

/-- Coordinate unit outer normal $\pm e_a$ for a uniform cube facet `(a, b)`. -/
def cubeNormal (i : Fin 3 × Bool) : E3 :=
  if i.2 then EuclideanSpace.single i.1 (1 : ℝ) else -EuclideanSpace.single i.1 (1 : ℝ)

/-- Affine half-space threshold for facet `i` of uniform cube cell `K`. -/
def cubeThreshold (M : ℕ) (K : Fin 3 → Fin M) (i : Fin 3 × Bool) : ℝ :=
  if i.2 then ((K i.1 : ℝ) + 1) / (M : ℝ) else -((K i.1 : ℝ) / (M : ℝ))

/-- Periodic partner cell index of `(K, (a, b))` in the $M \times M \times M$ grid. -/
def cubePartnerCell (M : ℕ) (hM : 0 < M) (K : Fin 3 → Fin M) (a : Fin 3) (b : Bool) :
    Fin 3 → Fin M :=
  Function.update K a
    (if b then ⟨((K a : ℕ) + 1) % M, Nat.mod_lt _ hM⟩
    else ⟨((K a : ℕ) + M - 1) % M, Nat.mod_lt _ hM⟩)

/-- Periodic integer lattice shift vector from cell `K` across facet `(a, b)`. -/
def cubeShift (M : ℕ) (K : Fin 3 → Fin M) (a : Fin 3) (b : Bool) (c : Fin 3) : ℤ :=
  if c = a then
    if b then (if (K a : ℕ) + 1 = M then -1 else 0)
    else (if (K a : ℕ) = 0 then 1 else 0)
  else 0

private def cubeGlobalIdx (M : ℕ) (K : Fin 3 → Fin M) (z : Fin 3 → ℤ) (a : Fin 3) : ℤ :=
  (K a : ℤ) + (M : ℤ) * z a

private lemma fin_pred_mod {M : ℕ} (hM : 0 < M) {k : ℕ} (hk : k < M) :
    (k + M - 1) % M = if k = 0 then M - 1 else k - 1 := by
  split_ifs with h0
  · subst h0; rw [zero_add]; exact Nat.mod_eq_of_lt (Nat.sub_lt hM zero_lt_one)
  · rw [show k + M - 1 = (k - 1) + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private lemma fin_succ_mod {M : ℕ} {k : ℕ} (hk : k < M) :
    (k + 1) % M = if k + 1 = M then 0 else k + 1 := by
  split_ifs with htop
  · rw [htop, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma inner_cubeNormal (x : E3) (a : Fin 3) (b : Bool) :
    ⟪x, cubeNormal (a, b)⟫ = if b then x a else -x a := by
  cases b <;> simp [cubeNormal, EuclideanSpace.inner_single_right]

lemma cubeNormal_unit (i : Fin 3 × Bool) : ‖cubeNormal i‖ = 1 := by
  rcases i with ⟨a, b⟩; cases b <;> simp [cubeNormal]

lemma cubeNormal_pairwise :
    Pairwise fun i j : Fin 3 × Bool ↦ cubeNormal i ≠ cubeNormal j := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne heq
  have hcoord := congrArg (fun v : E3 ↦ v a₁) heq
  rcases eq_or_ne a₁ a₂ with rfl | ha
  · have hb : b₁ ≠ b₂ := fun h ↦ hne (by subst h; rfl)
    cases b₁ <;> cases b₂ <;> simp [cubeNormal] at hcoord hb <;> norm_num at hcoord
  · cases b₁ <;> cases b₂ <;> simp [cubeNormal, ha] at hcoord

lemma mem_cubeOpen_iff (M : ℕ) (K : Fin 3 → Fin M) {x : E3} :
    x ∈ TauCeti.openPolyhedron cubeNormal (cubeThreshold M K) ↔
      ∀ a : Fin 3, (K a : ℝ) / M < x a ∧ x a < ((K a : ℝ) + 1) / M := by
  rw [TauCeti.mem_openPolyhedron_iff]
  refine ⟨fun hx a ↦ ?_, fun hx ⟨a, b⟩ ↦ ?_⟩
  · simpa [inner_cubeNormal, cubeThreshold] using And.intro (hx (a, false)) (hx (a, true))
  · cases b <;> simp only [inner_cubeNormal, cubeThreshold, Bool.false_eq_true, ↓reduceIte,
      neg_lt_neg_iff]
    exacts [(hx a).1, (hx a).2]

lemma mem_cubeClosed_iff (M : ℕ) (K : Fin 3 → Fin M) {x : E3} :
    x ∈ TauCeti.closedPolyhedron cubeNormal (cubeThreshold M K) ↔
      ∀ a : Fin 3, (K a : ℝ) / M ≤ x a ∧ x a ≤ ((K a : ℝ) + 1) / M := by
  rw [TauCeti.mem_closedPolyhedron_iff]
  refine ⟨fun hx a ↦ ?_, fun hx ⟨a, b⟩ ↦ ?_⟩
  · simpa [inner_cubeNormal, cubeThreshold] using And.intro (hx (a, false)) (hx (a, true))
  · cases b <;> simp only [inner_cubeNormal, cubeThreshold, Bool.false_eq_true, ↓reduceIte,
      neg_le_neg_iff]
    exacts [(hx a).1, (hx a).2]

lemma cubeOpen_nonempty {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) :
    (TauCeti.openPolyhedron cubeNormal (cubeThreshold M K)).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun a ↦ ((K a : ℝ) + 1 / 2) / M), (mem_cubeOpen_iff M K).mpr fun a ↦ ?_⟩
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  constructor <;> apply div_lt_div_of_pos_right <;> linarith

lemma cubeOpen_subset {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) :
    TauCeti.openPolyhedron cubeNormal (cubeThreshold M K) ⊆ unitCubeOpen := by
  intro x hx; rw [mem_cubeOpen_iff] at hx; rw [mem_unitCubeOpen_iff]
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM; intro a
  exact ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hm.le) (hx a).1,
    lt_of_lt_of_le (hx a).2 ((div_le_one hm).mpr (by exact_mod_cast (K a).isLt))⟩

lemma cubeOpen_isBounded {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) :
    IsBounded (TauCeti.openPolyhedron cubeNormal (cubeThreshold M K)) :=
  isBounded_unitCubeOpen.subset (cubeOpen_subset hM K)

lemma cubeOpen_pairwise_disjoint {M : ℕ} (hM : 0 < M) :
    Pairwise fun K₁ K₂ : Fin 3 → Fin M ↦
      Disjoint (TauCeti.openPolyhedron cubeNormal (cubeThreshold M K₁))
        (TauCeti.openPolyhedron cubeNormal (cubeThreshold M K₂)) := by
  intro K₁ K₂ hne; rw [Set.disjoint_left]; intro x hx1 hx2
  rw [mem_cubeOpen_iff] at hx1 hx2
  obtain ⟨a, ha⟩ : ∃ a, K₁ a ≠ K₂ a := not_forall.mp fun h ↦ hne (funext h)
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ha) with hlt | hlt
  · have : ((K₁ a : ℝ) + 1) / M ≤ (K₂ a : ℝ) / M :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm.le
    linarith [(hx1 a).2, (hx2 a).1]
  · have : ((K₂ a : ℝ) + 1) / M ≤ (K₁ a : ℝ) / M :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm.le
    linarith [(hx2 a).2, (hx1 a).1]

lemma cube_cover_closed {M : ℕ} (hM : 0 < M) :
    unitCubeClosed =
      ⋃ K : Fin 3 → Fin M, TauCeti.closedPolyhedron cubeNormal (cubeThreshold M K) := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  apply Subset.antisymm
  · intro x hx; rw [mem_unitCubeClosed_iff] at hx
    let K : Fin 3 → Fin M := fun a ↦
      ⟨min (Int.toNat (Int.floor ((M : ℝ) * x a))) (M - 1),
        lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)⟩
    refine Set.mem_iUnion.mpr ⟨K, (mem_cubeClosed_iff M K).mpr fun a ↦ ?_⟩
    have hxa := hx a; set n : ℕ := Int.toNat (Int.floor ((M : ℝ) * x a))
    have hn_cast : (n : ℝ) = (Int.floor ((M : ℝ) * x a) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hm.le hxa.1))
    have hn_le : (n : ℝ) ≤ (M : ℝ) * x a := hn_cast ▸ Int.floor_le _
    have hlt_n1 : (M : ℝ) * x a < (n : ℝ) + 1 := hn_cast ▸ Int.lt_floor_add_one _
    have hbds : (K a : ℝ) ≤ (M : ℝ) * x a ∧ (M : ℝ) * x a ≤ (K a : ℝ) + 1 := by
      by_cases hcap : n ≤ M - 1
      · rw [(by exact_mod_cast (min_eq_left hcap : (K a : ℕ) = n) : (K a : ℝ) = n)]
        exact ⟨hn_le, hlt_n1.le⟩
      · have hge : (M : ℝ) ≤ (M : ℝ) * x a :=
          le_trans (by exact_mod_cast (show M ≤ n by omega)) hn_le
        have hle : (M : ℝ) * x a ≤ M := by nlinarith
        rw [(by rw [show (K a : ℕ) = M - 1 from min_eq_right (by omega), Nat.cast_sub hM]; simp :
          (K a : ℝ) = (M : ℝ) - 1)]
        exact ⟨by linarith, by linarith⟩
    exact ⟨(div_le_iff₀ hm).mpr (by linarith [hbds.1]),
      (le_div_iff₀ hm).mpr (by linarith [hbds.2])⟩
  · refine Set.iUnion_subset fun K x hx ↦ ?_
    rw [mem_cubeClosed_iff] at hx; rw [mem_unitCubeClosed_iff]; intro a
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm.le) (hx a).1,
      le_trans (hx a).2 ((div_le_one hm).mpr (by exact_mod_cast (K a).isLt))⟩

lemma mem_cubeFacet_iff {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) (i : Fin 3 × Bool) {x : E3} :
    x ∈ TauCeti.polyhedronFacet cubeNormal (cubeThreshold M K) i ↔
      (∀ c : Fin 3, (K c : ℝ) / M ≤ x c ∧ x c ≤ ((K c : ℝ) + 1) / M) ∧
        x i.1 = if i.2 then ((K i.1 : ℝ) + 1) / M else (K i.1 : ℝ) / M := by
  rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter (cubeOpen_nonempty hM K),
    Set.mem_inter_iff, mem_cubeClosed_iff, TauCeti.mem_polyhedronHyperplane_iff]
  rcases i with ⟨a, b⟩; cases b <;> simp [inner_cubeNormal, cubeThreshold, neg_inj]

lemma mem_cubeOpenFacet_iff {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) (i : Fin 3 × Bool)
    {x : E3} :
    x ∈ TauCeti.openPolyhedronFacet cubeNormal (cubeThreshold M K) i ↔
      x i.1 = (if i.2 then ((K i.1 : ℝ) + 1) / M else (K i.1 : ℝ) / M) ∧
        ∀ c : Fin 3, c ≠ i.1 → (K c : ℝ) / M < x c ∧ x c < ((K c : ℝ) + 1) / M := by
  rw [TauCeti.openPolyhedronFacet_eq_of_nonempty (cubeOpen_nonempty hM K), Set.mem_ofPred_eq]
  rcases i with ⟨a, b⟩; have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun ⟨hi, hj⟩ ↦ ⟨by cases b <;> simpa [inner_cubeNormal, cubeThreshold] using hi,
      fun c hca ↦ by
        simpa [inner_cubeNormal, cubeThreshold] using
          And.intro (hj (c, false) (by simp [hca])) (hj (c, true) (by simp [hca]))⟩,
    fun ⟨hxa, hc⟩ ↦ ⟨by cases b <;> simp [inner_cubeNormal, cubeThreshold, hxa],
      fun ⟨c, b'⟩ hne ↦ ?_⟩⟩
  by_cases hca : c = a
  · subst hca; have hbb : b' ≠ b := fun h ↦ hne (by subst h; rfl)
    cases b <;> cases b' <;>
      simp only [inner_cubeNormal, cubeThreshold, Bool.false_eq_true, ↓reduceIte,
        neg_lt_neg_iff, hxa] at hbb ⊢
    exacts [absurd rfl hbb, div_lt_div_of_pos_right (by linarith) hm,
      div_lt_div_of_pos_right (by linarith) hm, absurd rfl hbb]
  · cases b' <;> simp only [inner_cubeNormal, cubeThreshold, Bool.false_eq_true, ↓reduceIte,
      neg_lt_neg_iff]
    exacts [(hc c hca).1, (hc c hca).2]

lemma cubeOpenFacet_nonempty {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) (i : Fin 3 × Bool) :
    (TauCeti.openPolyhedronFacet cubeNormal (cubeThreshold M K) i).Nonempty := by
  rcases i with ⟨a, b⟩
  refine ⟨WithLp.toLp 2 (fun c ↦
      if c = a then (if b then ((K a : ℝ) + 1) / M else (K a : ℝ) / M)
      else ((K c : ℝ) + 1 / 2) / M),
    (mem_cubeOpenFacet_iff hM K (a, b)).mpr ⟨by simp, fun c hca ↦ ?_⟩⟩
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  simp only [hca, ↓reduceIte]
  constructor <;> apply div_lt_div_of_pos_right <;> linarith

lemma cubePartner_involutive {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) (i : Fin 3 × Bool) :
    let p : Σ _ : Fin 3 → Fin M, Fin 3 × Bool := ⟨cubePartnerCell M hM K i.1 i.2, (i.1, !i.2)⟩
    (⟨cubePartnerCell M hM p.1 p.2.1 p.2.2, (p.2.1, !p.2.2)⟩ :
        Σ _ : Fin 3 → Fin M, Fin 3 × Bool) = ⟨K, i⟩ := by
  rcases i with ⟨a, b⟩; dsimp only [cubePartnerCell]; congr 1
  · funext c; by_cases hca : c = a
    · subst hca; simp only [Function.update_self]; have hlt : (K c : ℕ) < M := (K c).isLt
      cases b <;> dsimp <;> apply Fin.ext <;> dsimp
      · rw [fin_pred_mod hM hlt]; by_cases h0 : (K c : ℕ) = 0
        · simp [h0, Nat.sub_add_cancel hM]
        · simp [h0, show (K c : ℕ) - 1 + 1 = K c by omega, Nat.mod_eq_of_lt hlt]
      · rw [fin_succ_mod hlt]; by_cases htop : (K c : ℕ) + 1 = M
        · simp only [htop, ↓reduceIte, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hM zero_lt_one)]
          omega
        · simp only [htop, ↓reduceIte, show (K c : ℕ) + 1 + M - 1 = (K c : ℕ) + M by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · simp [Function.update_of_ne hca]
  · simp

lemma cubeShift_partner {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) (i : Fin 3 × Bool) :
    cubeShift M (cubePartnerCell M hM K i.1 i.2) i.1 (!i.2) = -cubeShift M K i.1 i.2 := by
  rcases i with ⟨a, b⟩; ext c; by_cases hca : c = a
  · subst hca
    simp only [Pi.neg_apply, cubeShift, cubePartnerCell, ↓reduceIte, Function.update_self]
    have hlt : (K c : ℕ) < M := (K c).isLt
    cases b
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, fin_pred_mod hM hlt]
      by_cases h0 : (K c : ℕ) = 0
      · simp [h0, Nat.sub_add_cancel hM]
      · simp [h0, show (K c : ℕ) - 1 + 1 ≠ M by omega]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fin_succ_mod hlt]
      by_cases htop : (K c : ℕ) + 1 = M <;> simp [htop]
  · simp [cubeShift, hca]

lemma cubeFacet_partner_mapsTo {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) (i : Fin 3 × Bool) :
    MapsTo (fun x ↦ x + intShiftE3 (cubeShift M K i.1 i.2))
      (TauCeti.polyhedronFacet cubeNormal (cubeThreshold M K) i)
      (TauCeti.polyhedronFacet cubeNormal
        (cubeThreshold M (cubePartnerCell M hM K i.1 i.2)) (i.1, !i.2)) := by
  rcases i with ⟨a, b⟩; intro x hx; rw [mem_cubeFacet_iff hM] at hx ⊢
  rcases hx with ⟨hxbox, hxa⟩; dsimp only at hxa ⊢
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hlt : (K a : ℕ) < M := (K a).isLt
  have hxa_new :
      (x + intShiftE3 (cubeShift M K a b)) a =
        if !b then ((cubePartnerCell M hM K a b a : ℝ) + 1) / M
        else (cubePartnerCell M hM K a b a : ℝ) / M := by
    simp only [PiLp.add_apply, intShiftE3_apply, cubeShift, cubePartnerCell, ↓reduceIte,
      Function.update_self]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, fin_pred_mod hM hlt] at hxa ⊢
      split_ifs with h0
      · rw [h0, Nat.cast_zero, zero_div] at hxa
        rw [Nat.cast_sub hM, hxa, zero_add, Int.cast_one, Nat.cast_one]
        field_simp [hm.ne']; ring
      · rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), hxa]; simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, fin_succ_mod hlt] at hxa ⊢
      split_ifs with htop
      · rw [hxa, (by exact_mod_cast htop : (K a : ℝ) + 1 = M), div_self hm.ne']; simp
      · rw [hxa]; simp
  refine ⟨fun c ↦ ?_, hxa_new⟩
  by_cases hca : c = a
  · subst hca; rw [hxa_new]
    cases b <;> dsimp
    · exact ⟨div_le_div_of_nonneg_right (by linarith) hm.le, le_rfl⟩
    · exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hm.le⟩
  · simpa [cubePartnerCell, cubeShift, hca] using hxbox c

lemma cubeCell_connected {M : ℕ} (hM : 0 < M) (K₁ K₂ : Fin 3 → Fin M) :
    Relation.ReflTransGen
      (fun A B : Fin 3 → Fin M ↦ ∃ i : Fin 3 × Bool, cubePartnerCell M hM A i.1 i.2 = B)
      K₁ K₂ := by
  let rel : (Fin 3 → Fin M) → (Fin 3 → Fin M) → Prop :=
    fun A B ↦ ∃ i : Fin 3 × Bool, cubePartnerCell M hM A i.1 i.2 = B
  have hstep_n : ∀ (a : Fin 3) (n : ℕ) (A : Fin 3 → Fin M),
      Relation.ReflTransGen rel A
        (Function.update A a ⟨((A a : ℕ) + n) % M, Nat.mod_lt _ hM⟩) := by
    intro a n; induction n with
    | zero =>
      intro A
      rw [show (⟨((A a : ℕ) + 0) % M, Nat.mod_lt _ hM⟩ : Fin M) = A a from
        Fin.ext (Nat.mod_eq_of_lt (A a).isLt), Function.update_eq_self]
    | succ n ih =>
      intro A; refine (ih A).trans (Relation.ReflTransGen.single ⟨(a, true), ?_⟩)
      funext c; by_cases hca : c = a
      · subst hca; simp only [cubePartnerCell, ↓reduceIte, Function.update_self]
        exact Fin.ext (by dsimp; rw [Nat.mod_add_mod, Nat.add_assoc])
      · simp [cubePartnerCell, hca]
  have haxis : ∀ (a : Fin 3) (A : Fin 3 → Fin M),
      Relation.ReflTransGen rel A (Function.update A a (K₂ a)) := by
    intro a A
    have heq : (⟨((A a : ℕ) + ((K₂ a : ℕ) + M - (A a : ℕ))) % M, Nat.mod_lt _ hM⟩ : Fin M) =
        K₂ a := Fin.ext (by
      dsimp; have hle : (A a : ℕ) ≤ (K₂ a : ℕ) + M := (A a).isLt.le.trans (Nat.le_add_left _ _)
      rw [Nat.add_sub_of_le hle, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (K₂ a).isLt)
    simpa [heq] using hstep_n a ((K₂ a : ℕ) + M - (A a : ℕ)) A
  let A₁ := Function.update K₁ 0 (K₂ 0); let A₂ := Function.update A₁ 1 (K₂ 1)
  have hA3 : Function.update A₂ 2 (K₂ 2) = K₂ := by ext c; fin_cases c <;> simp [A₂, A₁]
  rw [← hA3]; exact ((haxis 0 K₁).trans (haxis 1 A₁)).trans (haxis 2 A₂)

private lemma mem_cubeClosed_sub_intShiftE3_iff {M : ℕ} (hM : 0 < M) (y : E3)
    (K : Fin 3 → Fin M) (z : Fin 3 → ℤ) :
    y - intShiftE3 z ∈ TauCeti.closedPolyhedron cubeNormal (cubeThreshold M K) ↔
      ∀ a : Fin 3, (cubeGlobalIdx M K z a : ℝ) ≤ (M : ℝ) * y a ∧
        (M : ℝ) * y a ≤ (cubeGlobalIdx M K z a : ℝ) + 1 := by
  rw [mem_cubeClosed_iff]; have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine forall_congr' fun a ↦ ?_
  have hcast : (cubeGlobalIdx M K z a : ℝ) = (K a : ℝ) + (M : ℝ) * (z a : ℝ) := by
    simp [cubeGlobalIdx]
  rw [hcast, PiLp.sub_apply, intShiftE3_apply, div_le_iff₀ hm, le_div_iff₀ hm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma cubeGlobalIdx_injective {M : ℕ} {K₁ K₂ : Fin 3 → Fin M} {z₁ z₂ : Fin 3 → ℤ}
    (h : cubeGlobalIdx M K₁ z₁ = cubeGlobalIdx M K₂ z₂) : K₁ = K₂ ∧ z₁ = z₂ := by
  have hz : z₁ = z₂ := by
    ext a; have ha := congrFun h a; simp only [cubeGlobalIdx] at ha
    have hk1 : (0 : ℤ) ≤ K₁ a ∧ (K₁ a : ℤ) < M :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (K₁ a).isLt⟩
    have hk2 : (0 : ℤ) ≤ K₂ a ∧ (K₂ a : ℤ) < M :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (K₂ a).isLt⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (M : ℤ) ≤ (M : ℤ) * (z₂ a - z₁ a) := by nlinarith
      linarith
    · have : (M : ℤ) ≤ (M : ℤ) * (z₁ a - z₂ a) := by nlinarith
      linarith
  refine ⟨?_, hz⟩; subst hz; ext a
  have ha := congrFun h a; simp only [cubeGlobalIdx] at ha; omega

private lemma cubeGlobalIdx_step {M : ℕ} (hM : 0 < M) (K : Fin 3 → Fin M) (z : Fin 3 → ℤ)
    (a : Fin 3) (b : Bool) :
    cubeGlobalIdx M (cubePartnerCell M hM K a b) (z - cubeShift M K a b) =
      Function.update (cubeGlobalIdx M K z) a (cubeGlobalIdx M K z a + if b then 1 else -1) := by
  ext c; by_cases hca : c = a
  · subst hca
    simp only [cubeGlobalIdx, Pi.sub_apply, cubePartnerCell, cubeShift, ↓reduceIte,
      Function.update_self]
    have hlt : (K c : ℕ) < M := (K c).isLt
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, fin_pred_mod hM hlt]
      split_ifs with h0
      · rw [Nat.cast_sub hM, h0, Nat.cast_zero]; ring
      · rw [Int.ofNat_sub (Nat.pos_of_ne_zero h0)]; ring
    · simp only [↓reduceIte, fin_succ_mod hlt]
      split_ifs with htop
      · have : (K c : ℤ) + 1 = M := by exact_mod_cast htop
        rw [Nat.cast_zero]; linarith
      · push_cast; ring
  · simp [cubeGlobalIdx, cubePartnerCell, cubeShift, hca]

private lemma cubeStar_step_dir {M : ℕ} (hM : 0 < M) (y : E3) {K : Fin 3 → Fin M}
    {z : Fin 3 → ℤ} {a : Fin 3} (b : Bool) {idx_a : ℤ}
    (hy : y - intShiftE3 z ∈ TauCeti.closedPolyhedron cubeNormal (cubeThreshold M K))
    (hya_idx : (idx_a : ℝ) ≤ (M : ℝ) * y a ∧ (M : ℝ) * y a ≤ (idx_a : ℝ) + 1)
    (hdir : if b then cubeGlobalIdx M K z a < idx_a else idx_a < cubeGlobalIdx M K z a) :
    let q := (cubePartnerCell M hM K a b, z - cubeShift M K a b)
    y - intShiftE3 q.2 ∈ TauCeti.closedPolyhedron cubeNormal (cubeThreshold M q.1) ∧
      cubeGlobalIdx M q.1 q.2 = Function.update (cubeGlobalIdx M K z) a idx_a ∧
      y - intShiftE3 z ∈ TauCeti.polyhedronFacet cubeNormal (cubeThreshold M K) (a, b) := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hya := (mem_cubeClosed_sub_intShiftE3_iff hM y K z).mp hy a
  have hcast : (cubeGlobalIdx M K z a : ℝ) = (K a : ℝ) + (M : ℝ) * (z a : ℝ) := by
    simp [cubeGlobalIdx]
  have hmy_eq : (M : ℝ) * y a = (cubeGlobalIdx M K z a : ℝ) + (if b then 1 else 0) ∧
      idx_a = cubeGlobalIdx M K z a + if b then 1 else -1 := by
    cases b
    · have hle : (idx_a : ℝ) + 1 ≤ (cubeGlobalIdx M K z a : ℝ) := by
        exact_mod_cast (hdir : idx_a + 1 ≤ cubeGlobalIdx M K z a)
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨by linarith, by
        exact_mod_cast (show (idx_a : ℝ) = (cubeGlobalIdx M K z a : ℝ) + (-1) by linarith)⟩
    · have hle : (cubeGlobalIdx M K z a : ℝ) + 1 ≤ (idx_a : ℝ) := by
        exact_mod_cast (hdir : cubeGlobalIdx M K z a + 1 ≤ idx_a)
      simp only [↓reduceIte]
      exact ⟨by linarith, by
        exact_mod_cast (show (idx_a : ℝ) = (cubeGlobalIdx M K z a : ℝ) + 1 by linarith)⟩
  have hfacet : y - intShiftE3 z ∈
      TauCeti.polyhedronFacet cubeNormal (cubeThreshold M K) (a, b) := by
    rw [mem_cubeFacet_iff hM]; refine ⟨(mem_cubeClosed_iff M K).mp hy, ?_⟩
    rw [PiLp.sub_apply, intShiftE3_apply]
    have hmy := hmy_eq.1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmy ⊢ <;>
      exact eq_div_of_mul_eq hm.ne' (by linarith)
  have hq_idx : cubeGlobalIdx M (cubePartnerCell M hM K a b) (z - cubeShift M K a b) =
      Function.update (cubeGlobalIdx M K z) a idx_a := by
    rw [cubeGlobalIdx_step hM K z a b, hmy_eq.2]
  have hq_mem : y - intShiftE3 (z - cubeShift M K a b) ∈
      TauCeti.closedPolyhedron cubeNormal (cubeThreshold M (cubePartnerCell M hM K a b)) := by
    rw [mem_cubeClosed_sub_intShiftE3_iff hM]; intro c; rw [hq_idx]
    by_cases hca : c = a
    · subst hca; simpa using hya_idx
    · simpa [hca] using (mem_cubeClosed_sub_intShiftE3_iff hM y K z).mp hy c
  exact ⟨hq_mem, hq_idx, hfacet⟩

lemma cubeStar_connected {M : ℕ} (hM : 0 < M) (y : E3) {K₁ K₂ : Fin 3 → Fin M}
    {z₁ z₂ : Fin 3 → ℤ}
    (hy₁ : y - intShiftE3 z₁ ∈ TauCeti.closedPolyhedron cubeNormal (cubeThreshold M K₁))
    (hy₂ : y - intShiftE3 z₂ ∈ TauCeti.closedPolyhedron cubeNormal (cubeThreshold M K₂)) :
    Relation.ReflTransGen (fun a b : (Fin 3 → Fin M) × (Fin 3 → ℤ) ↦
      ∃ i : Fin 3 × Bool,
        y - intShiftE3 a.2 ∈ TauCeti.polyhedronFacet cubeNormal (cubeThreshold M a.1) i ∧
        b = (cubePartnerCell M hM a.1 i.1 i.2, a.2 - cubeShift M a.1 i.1 i.2))
      (K₁, z₁) (K₂, z₂) := by
  let rel : ((Fin 3 → Fin M) × (Fin 3 → ℤ)) → ((Fin 3 → Fin M) × (Fin 3 → ℤ)) → Prop :=
    fun a b ↦ ∃ i : Fin 3 × Bool,
      y - intShiftE3 a.2 ∈ TauCeti.polyhedronFacet cubeNormal (cubeThreshold M a.1) i ∧
      b = (cubePartnerCell M hM a.1 i.1 i.2, a.2 - cubeShift M a.1 i.1 i.2)
  let idx₂ := cubeGlobalIdx M K₂ z₂
  have hy₂_idx := (mem_cubeClosed_sub_intShiftE3_iff hM y K₂ z₂).mp hy₂
  have hstep_axis : ∀ (a : Fin 3) (p : (Fin 3 → Fin M) × (Fin 3 → ℤ)),
      y - intShiftE3 p.2 ∈ TauCeti.closedPolyhedron cubeNormal (cubeThreshold M p.1) →
      ∃ q : (Fin 3 → Fin M) × (Fin 3 → ℤ),
        y - intShiftE3 q.2 ∈ TauCeti.closedPolyhedron cubeNormal (cubeThreshold M q.1) ∧
        cubeGlobalIdx M q.1 q.2 = Function.update (cubeGlobalIdx M p.1 p.2) a (idx₂ a) ∧
        Relation.ReflTransGen rel p q := by
    rintro a ⟨K, z⟩ hy
    rcases lt_trichotomy (cubeGlobalIdx M K z a) (idx₂ a) with hlt | heq | hgt
    · obtain ⟨hmem, hidx, hfac⟩ := cubeStar_step_dir hM y true hy (hy₂_idx a) hlt
      exact ⟨_, hmem, hidx, Relation.ReflTransGen.single ⟨(a, true), hfac, rfl⟩⟩
    · refine ⟨(K, z), hy, ?_, Relation.ReflTransGen.refl⟩
      rw [← heq]; exact (Function.update_eq_self a (cubeGlobalIdx M K z)).symm
    · obtain ⟨hmem, hidx, hfac⟩ := cubeStar_step_dir hM y false hy (hy₂_idx a) hgt
      exact ⟨_, hmem, hidx, Relation.ReflTransGen.single ⟨(a, false), hfac, rfl⟩⟩
  obtain ⟨q₀, hmem₀, hidx₀, hr₀⟩ := hstep_axis 0 (K₁, z₁) hy₁
  obtain ⟨q₁, hmem₁, hidx₁, hr₁⟩ := hstep_axis 1 q₀ hmem₀
  obtain ⟨q₂, _, hidx₂, hr₂⟩ := hstep_axis 2 q₁ hmem₁
  have hq₂_idx : cubeGlobalIdx M q₂.1 q₂.2 = cubeGlobalIdx M K₂ z₂ := by
    rw [hidx₂, hidx₁, hidx₀]; ext c; fin_cases c <;> simp [idx₂]
  obtain ⟨hK_eq, hz_eq⟩ := cubeGlobalIdx_injective hq₂_idx
  rw [← (Prod.ext hK_eq hz_eq : q₂ = (K₂, z₂))]
  exact (hr₀.trans hr₁).trans hr₂

end UniformCubeHelpers

/-! ### Section 2: Uniform Periodic Cube Partition and Mesh Properties -/

section UniformCubePartition

/-- Uniform $M \times M \times M$ periodic Cartesian cube partition of $[0, 1]^3$. -/
@[expose] def uniformCubePartition (M : ℕ) (hM : 0 < M) : PeriodicPolyhedralPartition where
  Cell := Fin 3 → Fin M
  cellFintype := inferInstance
  cellDecEq := inferInstance
  cellNonempty := ⟨fun _ ↦ ⟨0, hM⟩⟩
  facetIdx _ := Fin 3 × Bool
  facetFintype _ := inferInstance
  facetDecEq _ := inferInstance
  normal _ i := cubeNormal i
  threshold K i := cubeThreshold M K i
  normal_unit _ i := cubeNormal_unit i
  normal_pairwise _ := cubeNormal_pairwise
  cellOpen_nonempty K := cubeOpen_nonempty hM K
  cellOpen_isBounded K := cubeOpen_isBounded hM K
  cellOpen_subset K := cubeOpen_subset hM K
  pairwise_disjoint := cubeOpen_pairwise_disjoint hM
  cover_closed := cube_cover_closed hM
  openFacet_nonempty K i := cubeOpenFacet_nonempty hM K i
  partner K i := ⟨cubePartnerCell M hM K i.1 i.2, (i.1, !i.2)⟩
  shift K i := cubeShift M K i.1 i.2
  partner_involutive K i := cubePartner_involutive hM K i
  partner_ne K i h := by
    have hb : (!i.2) = i.2 := congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp h).2)
    cases i.2 <;> simp at hb
  shift_partner K i := cubeShift_partner hM K i
  normal_partner K i := by rcases i with ⟨a, b⟩; cases b <;> simp [cubeNormal]
  facet_partner_mapsTo K i := cubeFacet_partner_mapsTo hM K i
  cell_connected K₁ K₂ := cubeCell_connected hM K₁ K₂
  star_connected y {_ _ _ _} hy₁ hy₂ := cubeStar_connected hM y hy₁ hy₂

private lemma uniformCube_cellDiam_eq {M : ℕ} (hM : 0 < M)
    (K : (uniformCubePartition M hM).Cell) :
    (uniformCubePartition M hM).cellDiam K =
      Metric.diam ((uniformCubePartition M hM).cellOpen K) :=
  (uniformCubePartition M hM).cellDiam_def K

private lemma uniformCube_meshSize_eq {M : ℕ} (hM : 0 < M) :
    (uniformCubePartition M hM).meshSize =
      Finset.univ.sup' Finset.univ_nonempty (uniformCubePartition M hM).cellDiam :=
  (uniformCubePartition M hM).meshSize_def

/-- Each open cell `K` of `uniformCubePartition M hM` coincides with the axis-aligned open
hyperrectangle $\prod_{a=0}^2 (K_a / M, (K_a + 1) / M)$. -/
theorem cellOpen_uniformCubePartition_eq_openBox {M : ℕ} (hM : 0 < M)
    (K : (uniformCubePartition M hM).Cell) :
    (uniformCubePartition M hM).cellOpen K =
      (FiniteElement.openBox (fun a ↦ (K a : ℝ) / M)
        (fun a ↦ ((K a : ℝ) + 1) / M) : Set E3) := by
  let K' : Fin 3 → Fin M := K; ext x
  rw [PeriodicPolyhedralPartition.cellOpen_def, SetLike.mem_coe, FiniteElement.mem_openBox_iff]
  exact mem_cubeOpen_iff M K'

/-- Every cell of `uniformCubePartition M hM` has diameter at most $\sqrt{3} / M$. -/
theorem cellDiam_uniformCubePartition_le {M : ℕ} (hM : 0 < M)
    (K : (uniformCubePartition M hM).Cell) :
    (uniformCubePartition M hM).cellDiam K ≤ Real.sqrt 3 / M := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM; rw [uniformCube_cellDiam_eq]
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  rw [cellOpen_uniformCubePartition_eq_openBox hM K, SetLike.mem_coe,
    FiniteElement.mem_openBox_iff] at hx hy
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsqrt : Real.sqrt 3 / M = Real.sqrt (∑ _a : Fin 3, (1 / (M : ℝ)) ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
  rw [hsqrt]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ ?_)
  have hxa := hx a; have hya := hy a
  have hgap : ((K a : ℝ) + 1) / M - (K a : ℝ) / M = 1 / M := by ring
  have hdiff : |x a - y a| ≤ 1 / (M : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x a - y a)]) hdiff

/-- Every cell of `uniformCubePartition M hM` has exact diameter $\sqrt{3} / M$. -/
theorem cellDiam_uniformCubePartition {M : ℕ} (hM : 0 < M)
    (K : (uniformCubePartition M hM).Cell) :
    (uniformCubePartition M hM).cellDiam K = Real.sqrt 3 / M := by
  refine le_antisymm (cellDiam_uniformCubePartition_le hM K) ?_
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set δ : ℝ := min (1 / (4 * (M : ℝ))) (ε / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h2δ : 2 * δ < 1 / (M : ℝ) := by
    have h1 : δ ≤ 1 / (4 * (M : ℝ)) := min_le_left _ _
    have h2 : 1 / (2 * (M : ℝ)) < 1 / (M : ℝ) := div_lt_div_of_pos_left one_pos hm (by linarith)
    linarith [show 2 * (1 / (4 * (M : ℝ))) = 1 / (2 * (M : ℝ)) by ring]
  have hgap : ∀ a : Fin 3, ((K a : ℝ) + 1) / M - (K a : ℝ) / M = 1 / M := fun a ↦ by ring
  let x₀ : E3 := WithLp.toLp 2 fun a ↦ (K a : ℝ) / M + δ
  let x₁ : E3 := WithLp.toLp 2 fun a ↦ ((K a : ℝ) + 1) / M - δ
  have hmem : ∀ x : E3, (∀ a, (K a : ℝ) / M < x a ∧ x a < ((K a : ℝ) + 1) / M) →
      x ∈ (uniformCubePartition M hM).cellOpen K := fun x hx ↦ by
    rwa [cellOpen_uniformCubePartition_eq_openBox hM K, SetLike.mem_coe,
      FiniteElement.mem_openBox_iff]
  have hx₀ : x₀ ∈ (uniformCubePartition M hM).cellOpen K :=
    hmem x₀ fun a ↦ ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith [hgap a]⟩
  have hx₁ : x₁ ∈ (uniformCubePartition M hM).cellOpen K :=
    hmem x₁ fun a ↦ ⟨by dsimp [x₁]; linarith [hgap a], by dsimp [x₁]; linarith⟩
  have hdist_le : dist x₀ x₁ ≤ (uniformCubePartition M hM).cellDiam K := by
    rw [uniformCube_cellDiam_eq]
    exact Metric.dist_le_diam_of_mem
      (by rw [PeriodicPolyhedralPartition.cellOpen_def]
          exact (uniformCubePartition M hM).cellOpen_isBounded K) hx₀ hx₁
  have hdist_eq : dist x₀ x₁ = Real.sqrt 3 * (1 / (M : ℝ) - 2 * δ) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hcomp : ∀ a : Fin 3, ‖(x₀ - x₁) a‖ ^ 2 = (1 / (M : ℝ) - 2 * δ) ^ 2 := fun a ↦ by
      have heq : (x₀ - x₁) a = -(1 / (M : ℝ) - 2 * δ) := by
        change x₀ a - x₁ a = _; dsimp only [x₀, x₁]; ring
      rw [heq, Real.norm_eq_abs, abs_neg, sq_abs]
    simp_rw [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hδ_le_eps : δ ≤ ε / 8 := min_le_right _ _
  have hmul : Real.sqrt 3 * (2 * δ) ≤ 2 * (2 * (ε / 8)) := by nlinarith [Real.sqrt_nonneg 3]
  linarith [show Real.sqrt 3 * (1 / (M : ℝ) - 2 * δ) = Real.sqrt 3 / M - Real.sqrt 3 * (2 * δ)
    by ring]

/-- The mesh size of `uniformCubePartition M hM` equals $\sqrt{3} / M$. -/
theorem meshSize_uniformCubePartition_eq {M : ℕ} (hM : 0 < M) :
    (uniformCubePartition M hM).meshSize = Real.sqrt 3 / M := by
  rw [uniformCube_meshSize_eq]
  refine le_antisymm (Finset.sup'_le _ _ fun K _ ↦ (cellDiam_uniformCubePartition hM K).le) ?_
  have hK : (fun _ : Fin 3 ↦ (⟨0, hM⟩ : Fin M)) ∈ Finset.univ := Finset.mem_univ _
  exact (cellDiam_uniformCubePartition hM (fun _ ↦ ⟨0, hM⟩)).symm.le.trans (Finset.le_sup' _ hK)

/-- Upper bound `meshSize ≤ √3 / M` for `uniformCubePartition M hM`. -/
theorem meshSize_uniformCubePartition_le {M : ℕ} (hM : 0 < M) :
    (uniformCubePartition M hM).meshSize ≤ Real.sqrt 3 / M :=
  (meshSize_uniformCubePartition_eq hM).le

/-- Strict positivity of the mesh size of `uniformCubePartition M hM`. -/
theorem meshSize_uniformCubePartition_pos {M : ℕ} (hM : 0 < M) :
    0 < (uniformCubePartition M hM).meshSize := by
  rw [meshSize_uniformCubePartition_eq hM]
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM; positivity

/-- Every cell of `uniformCubePartition M hM` is a cube of unit aspect ratio `γ = 1`. -/
theorem hasBoundedAspectRatio_uniformCubePartition {M : ℕ} (hM : 0 < M)
    (K : (uniformCubePartition M hM).Cell) :
    FiniteElement.HasBoundedAspectRatio
      (fun a ↦ (K a : ℝ) / M) (fun a ↦ ((K a : ℝ) + 1) / M) 1 := by
  let K' : Fin 3 → Fin M := K
  change FiniteElement.HasBoundedAspectRatio
    (fun a ↦ (K' a : ℝ) / M) (fun a ↦ ((K' a : ℝ) + 1) / M) 1
  rw [FiniteElement.hasBoundedAspectRatio_iff]
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨one_pos, fun a ↦ div_lt_div_of_pos_right (by linarith) hm, fun a ↦ ?_⟩
  rw [FiniteElement.boxMeshSize_def]; split_ifs with h
  · rw [one_mul]; refine Finset.sup'_le _ _ fun b _ ↦ ?_
    linarith [show ((K' b : ℝ) + 1) / M - (K' b : ℝ) / M = 1 / M by ring,
      show ((K' a : ℝ) + 1) / M - (K' a : ℝ) / M = 1 / M by ring]
  · exact absurd Finset.univ_nonempty h

end UniformCubePartition

/-! ### Section 3: Non-Constant Periodic $\mathbb{Q}_k$ Hat Element and Joint Non-Vacuity -/

section HatElementAndNonVacuity

private lemma hatLeft_mem_localPolySpace {k : ℕ} (hk : 1 ≤ k) :
    (fun x : E3 ↦ 2 * x 0) ∈ localPolySpace .rectangular k := by
  rw [localPolySpace_rectangular]
  have hfun : (fun x : E3 ↦ 2 * x 0) =
      (2 : ℝ) • FiniteElement.monomialFun (Pi.single 0 (1 : ℕ)) := by
    ext x; rw [Pi.smul_apply, smul_eq_mul, FiniteElement.monomialFun_def, Fin.prod_univ_three]
    simp
  rw [hfun]
  refine Submodule.smul_mem _ 2 (FiniteElement.monomialFun_mem_coordPolySubmodule fun i ↦ ?_)
  fin_cases i <;> simp [hk]

private lemma hatRight_mem_localPolySpace {k : ℕ} (hk : 1 ≤ k) :
    (fun x : E3 ↦ 2 - 2 * x 0) ∈ localPolySpace .rectangular k :=
  (localPolySpace .rectangular k).sub_mem
    (const_mem_localPolySpace .rectangular k 2) (hatLeft_mem_localPolySpace hk)

/-- Continuous periodic $\mathbb{Q}_k$ hat element ($k \ge 1$) on the $2 \times 2 \times 2$
uniform cube mesh: $x \mapsto 2 x_0$ when $K_0 = 0$ and $x \mapsto 2 - 2 x_0$ when $K_0 = 1$. -/
def periodicHatBrokenPoly (k : ℕ) (hk : 1 ≤ k) :
    BrokenPoly (uniformCubePartition 2 (by norm_num)) .rectangular k where
  cellPoly K :=
    if K 0 = 0 then ⟨fun x ↦ 2 * x 0, hatLeft_mem_localPolySpace hk⟩
    else ⟨fun x ↦ 2 - 2 * x 0, hatRight_mem_localPolySpace hk⟩

/-- Pointwise cell formula for `periodicHatBrokenPoly`. -/
lemma periodicHatBrokenPoly_apply {k : ℕ} (hk : 1 ≤ k)
    (K : (uniformCubePartition 2 (by norm_num)).Cell) (x : E3) :
    ((periodicHatBrokenPoly k hk).cellPoly K : E3 → ℝ) x =
      if K 0 = 0 then 2 * x 0 else 2 - 2 * x 0 := by
  dsimp [periodicHatBrokenPoly]; split_ifs <;> rfl

/-- The periodic $\mathbb{Q}_k$ hat element `periodicHatBrokenPoly k hk` has identically zero
facet jump across every facet (interior and periodic boundary) of the $2 \times 2 \times 2$
cube mesh. -/
theorem periodicHatBrokenPoly_facetJump_eq_zero {k : ℕ} (hk : 1 ≤ k)
    (K : (uniformCubePartition 2 (by norm_num)).Cell)
    (i : (uniformCubePartition 2 (by norm_num)).facetIdx K) {x : E3}
    (hx : x ∈ (uniformCubePartition 2 (by norm_num)).facet K i) :
    facetJump (periodicHatBrokenPoly k hk) K i x = 0 := by
  rw [facetJump_def, tracePlus_def, traceMinus_def, sub_eq_zero,
    periodicHatBrokenPoly_apply, periodicHatBrokenPoly_apply]
  rw [PeriodicPolyhedralPartition.facet_def] at hx
  let K' : Fin 3 → Fin 2 := K; let i' : Fin 3 × Bool := i
  have hM2 : (0 : ℕ) < 2 := by norm_num
  change (if cubePartnerCell 2 hM2 K' i'.1 i'.2 0 = 0
      then 2 * (x + intShiftE3 (cubeShift 2 K' i'.1 i'.2)) 0
      else 2 - 2 * (x + intShiftE3 (cubeShift 2 K' i'.1 i'.2)) 0) =
    if K' 0 = 0 then 2 * x 0 else 2 - 2 * x 0
  have hx' : x ∈ TauCeti.polyhedronFacet cubeNormal (cubeThreshold 2 K') i' := hx
  rw [mem_cubeFacet_iff hM2] at hx'
  rcases hx' with ⟨_, hxa⟩; rcases i' with ⟨a, b⟩; dsimp only at hxa ⊢
  by_cases ha0 : a = 0
  · subst ha0
    rcases (by omega : (K' 0 : ℕ) = 0 ∨ (K' 0 : ℕ) = 1) with h0 | h1
    · have hfin0 : K' 0 = 0 := Fin.ext h0
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, h0, Nat.cast_zero, zero_div] at hxa
        simp [cubePartnerCell, cubeShift, hfin0, hxa]
      · simp only [↓reduceIte, h0, Nat.cast_zero, zero_add] at hxa
        simp [cubePartnerCell, cubeShift, hfin0, hxa]; norm_num
    · have hfin1 : K' 0 = 1 := Fin.ext h1
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, h1, Nat.cast_one] at hxa
        simp [cubePartnerCell, cubeShift, hfin1, hxa]; norm_num
      · simp only [↓reduceIte, h1, Nat.cast_one] at hxa
        simp [cubePartnerCell, cubeShift, hfin1, hxa]
  · simp [cubePartnerCell, cubeShift, Ne.symm ha0]

/-- `periodicHatBrokenPoly k hk` is genuinely non-constant on the mesh. -/
theorem periodicHatBrokenPoly_nonconst {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ c : ℝ, ∀ (K : (uniformCubePartition 2 (by norm_num)).Cell) (x : E3),
      ((periodicHatBrokenPoly k hk).cellPoly K : E3 → ℝ) x = c := by
  rintro ⟨c, hc⟩
  let K₀ : (uniformCubePartition 2 (by norm_num)).Cell := fun _ ↦ 0
  have h0 := hc K₀ 0; have h1 := hc K₀ (WithLp.toLp 2 ![1 / 2, 0, 0])
  rw [periodicHatBrokenPoly_apply] at h0 h1
  simp only [PiLp.zero_apply, mul_zero, Matrix.cons_val_zero, mul_one_div, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, div_self] at h0 h1
  change (if (0 : Fin 2) = 0 then (0 : ℝ) else 2 - 0) = c at h0
  change (if (0 : Fin 2) = 0 then (1 : ℝ) else 2 - 1) = c at h1
  simp only [↓reduceIte] at h0 h1; linarith

/-- Joint non-vacuity of the continuum scaled RTE standing assumptions
(`RTEStandingAssumptions`) with non-constant positive coefficients $\sigma_{\mathrm{t}}$,
$\sigma_{\mathrm{a}}$ and source $f$, together with a non-trivial periodic uniform cube mesh
`T` (`card T.Cell > 1`, `0 < T.meshSize < 1`) and a non-constant continuous periodic
$\mathbb{Q}_1$ broken polynomial `v` with zero facet jumps. -/
theorem exists_nondegenerate_standing_and_mesh_witness :
    ∃ (ε : ℝ) (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
      (T : PeriodicPolyhedralPartition) (v : BrokenPoly T .rectangular 1),
      RTEStandingAssumptions ε σ_t σ_a f ∧
      (¬ ∃ c : ℝ, ∀ x, σ_t x = c) ∧
      (¬ ∃ c : ℝ, ∀ x, σ_a x = c) ∧
      (¬ ∃ c : ℝ, ∀ x ω, f x ω = c) ∧
      1 < Fintype.card T.Cell ∧
      0 < T.meshSize ∧
      T.meshSize < 1 ∧
      (∀ (K : T.Cell) (i : T.facetIdx K) (x : E3),
        x ∈ T.facet K i → facetJump v K i x = 0) ∧
      (¬ ∃ c : ℝ, ∀ K x, (v.cellPoly K : E3 → ℝ) x = c) := by
  let k0 : Fin 3 → ℤ := Pi.single 0 1
  let φ : T3 → ℝ := fun x ↦ (UnitAddTorus.mFourier k0 x).re
  have hφ_cont : Continuous φ := Complex.continuous_re.comp (UnitAddTorus.mFourier k0).continuous
  have hφ_abs : ∀ x : T3, |φ x| ≤ 1 := fun x ↦ by
    have h1 := (Complex.abs_re_le_norm (UnitAddTorus.mFourier k0 x)).trans
      ((UnitAddTorus.mFourier k0).norm_coe_le_norm x)
    rwa [UnitAddTorus.mFourier_norm] at h1
  let x₀ : T3 := 0; let x₁ : T3 := toUnitAddTorus (WithLp.toLp 2 ![1 / 2, 0, 0])
  have hφ_x₀ : φ x₀ = 1 := by simp [φ, x₀, k0, UnitAddTorus.mFourier_single]
  have hφ_x₁ : φ x₁ = -1 := by
    dsimp [φ, k0]
    rw [UnitAddTorus.mFourier_single, show x₁ 0 = ((1 / 2 : ℝ) : UnitAddCircle) from by
        simp [x₁, MeasureTheory.toUnitAddTorus_apply], fourier_coe_apply,
      show (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / (1 : ℝ)) =
        Real.pi * Complex.I from by push_cast; ring, Complex.exp_pi_mul_I]
    simp
  let ε : ℝ := 1 / 2; let σ_t : T3 → ℝ := fun x ↦ 2 + φ x
  let σ_a : T3 → ℝ := fun x ↦ 1 + φ x / 2; let f : T3 → S2 → ℝ := fun x ω ↦ φ x + (ω : E3) 0
  let T := uniformCubePartition 2 (by norm_num); let v := periodicHatBrokenPoly 1 le_rfl
  have hσ_bds : ∀ x : T3, (1 ≤ σ_t x ∧ σ_t x ≤ 3) ∧ (1 / 2 ≤ σ_a x ∧ σ_a x ≤ 3 / 2) := fun x ↦ by
    have hx := abs_le.mp (hφ_abs x); dsimp [σ_t, σ_a]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hfin_sphere : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas
  have hf_cont : Continuous (Function.uncurry f) :=
    (hφ_cont.comp continuous_fst).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (continuous_subtype_val.comp continuous_snd))
  have hf_bound : ∀ p : T3 × S2, ‖Function.uncurry f p‖ ≤ 2 := fun p ↦ by
    have hcoord : |(p.2 : E3) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.2.2] using
        PiLp.norm_apply_le (p.2 : E3) 0
    have hp := abs_le.mp (hφ_abs p.1); have hqc := abs_le.mp hcoord
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hmemTop : ∀ {g : T3 → ℝ} (C : ℝ), Continuous g → (∀ x, 0 ≤ g x ∧ g x ≤ C) →
      MemLp g ⊤ volume := fun C hg hbd ↦
    MemLp.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hbd x).1, (hbd x).2], (hbd x).2⟩)
  have hstand : RTEStandingAssumptions ε σ_t σ_a f :=
    { eps_pos := by norm_num
      eps_lt_one := by norm_num
      sigmaT_memLp_top := hmemTop 3 (continuous_const.add hφ_cont) fun x ↦
        ⟨by linarith [(hσ_bds x).1.1], (hσ_bds x).1.2⟩
      sigmaA_memLp_top := hmemTop (3 / 2) (continuous_const.add (hφ_cont.div_const 2)) fun x ↦
        ⟨by linarith [(hσ_bds x).2.1], (hσ_bds x).2.2⟩
      sigmaS_pos_bound := ⟨5 / 8, by norm_num, Filter.Eventually.of_forall fun x ↦ by
        simp only [sigmaScattEps_apply, ε]; linarith [(hσ_bds x).1.1, (hσ_bds x).2.2]⟩
      sigmaA_pos_bound := ⟨1 / 2, by norm_num, Filter.Eventually.of_forall fun x ↦ (hσ_bds x).2.1⟩
      source_memLp_two := MemLp.of_bound hf_cont.aestronglyMeasurable 2
        (Filter.Eventually.of_forall hf_bound) }
  have hcard : 1 < Fintype.card T.Cell := by change 1 < Fintype.card (Fin 3 → Fin 2); simp
  have hmesh_lt : T.meshSize < 1 := by
    rw [meshSize_uniformCubePartition_eq (by norm_num)]
    have hsqrt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  refine ⟨ε, σ_t, σ_a, f, T, v, hstand, ?_, ?_, ?_, hcard,
    meshSize_uniformCubePartition_pos (by norm_num), hmesh_lt,
    fun K i x hx ↦ periodicHatBrokenPoly_facetJump_eq_zero le_rfl K i hx,
    periodicHatBrokenPoly_nonconst le_rfl⟩
  · rintro ⟨c, hc⟩; have h0 := hc x₀; have h1 := hc x₁; dsimp [σ_t] at h0 h1; linarith
  · rintro ⟨c, hc⟩; have h0 := hc x₀; have h1 := hc x₁; dsimp [σ_a] at h0 h1; linarith
  · rintro ⟨c, hc⟩
    let ω₀ : S2 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    have h0 := hc x₀ ω₀; have h1 := hc x₁ ω₀; dsimp [f] at h0 h1; linarith

end HatElementAndNonVacuity

end Papers.arxiv_2404_10159

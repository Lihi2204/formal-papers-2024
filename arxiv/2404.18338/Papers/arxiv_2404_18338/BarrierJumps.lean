module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyao Xu, Dennis Gläser, "An extension of
   the box method discrete fracture model (Box-DFM) to include low-permeable barriers with
   minimal additional degrees of freedom", arXiv:2404.18338 (v1),
   https://arxiv.org/abs/2404.18338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18338.ExtendedNodes

/-!
# Barrier Edge Traces and Nodal Jumps

Formalizes the inside/outside extended dual nodes along oriented interior mesh facets
(`insideStartNode`, `insideEndNode`, `outsideStartNode`, `outsideEndNode`), partner-facet
orientation matching (`partner_start_end_cases`), endpoint pressure jumps (`jumpStart`, `jumpEnd`),
linear trace-jump evaluation along parametrized barrier edges (`cellAffine_partner_sub_edgeParam`),
partner-invariance of the barrier jump bilinear form (`jumpBilin_interiorPartner`), and the
sum-of-squares decomposition (`jumpQuad_eq_sum_squares`) from Xu and Gläser (`arXiv:2404.18338v1`,
Section 3.2 and Appendix A), proved entirely under standard Lean axioms.

## Main declarations

* `insideStartNode`, `insideEndNode`, `outsideStartNode`, `outsideEndNode`,
  `insideStartNode_ne_insideEndNode`, `outsideStartNode_eq_insideStartNode_of_notMem`,
  `outsideEndNode_eq_insideEndNode_of_notMem`, `partner_start_end_cases`.
* `jumpStart`, `jumpEnd`, `jumpStart_of_notMem_barriers`, `jumpEnd_of_notMem_barriers`,
  `jumpStart_lagrangeBasisVec`, `jumpEnd_lagrangeBasisVec`.
* `cellAffine_partner_sub_edgeParam`, `jump_interiorPartner_cases_two`,
  `jump_interiorPartner_cases`, `jumpStart_sq_add_jumpEnd_sq_interiorPartner`,
  `jumpStart_add_jumpEnd_sq_interiorPartner`, `jumpBilin_interiorPartner`,
  `jumpQuad_eq_sum_squares`.

## Source correspondence

* `main.tex` (`arXiv:2404.18338v1`): Section 3.2 (Eq. (3.5))
  and Appendix A (endpoint jumps `[\![v]\!]_a`, `[\![v]\!]_b` and quadratic
  sum-of-squares identity).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18338

open FiniteElement
open scoped RealInnerProductSpace

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

private lemma apply_edgeParam (a : Vec2 →ᵃ[ℝ] ℝ) (T : Tri2) (f : Fin 3) (t : ℝ) :
    a (edgeParam T f t) = (1 - t) * a (edgeStart T f) + t * a (edgeEnd T f) := by
  rw [show edgeParam T f t = AffineMap.lineMap (edgeStart T f) (edgeEnd T f) t by
      rw [edgeParam_def, AffineMap.lineMap_apply_module],
    AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  simp [smul_eq_mul]

section BarrierEdgeJumps

variable {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
variable (hmesh : IsConformingMesh Ω mesh σ Q) (barriers : Finset (Tri2 × Fin 3))

/-- Extended node on the inside triangle `p.1` at the start endpoint of interior facet `p`. -/
def insideStartNode (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    ExtendedNode hmesh barriers :=
  cornerNode hmesh barriers ⟨(p.1, startIdx p.2), (mem_interiorMeshFacets_iff.mp hp).1⟩

/-- Extended node on the inside triangle `p.1` at the end endpoint of interior facet `p`. -/
def insideEndNode (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    ExtendedNode hmesh barriers :=
  cornerNode hmesh barriers ⟨(p.1, endIdx p.2), (mem_interiorMeshFacets_iff.mp hp).1⟩

/-- Extended node on the partner triangle at the start endpoint of interior facet `p`. -/
def outsideStartNode (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    ExtendedNode hmesh barriers :=
  cornerNode hmesh barriers
    ⟨((hmesh.interiorPartner p).1, partnerVertex hmesh hp (startIdx p.2) (startIdx_ne p.2)),
     (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1⟩

/-- Extended node on the partner triangle at the end endpoint of interior facet `p`. -/
def outsideEndNode (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    ExtendedNode hmesh barriers :=
  cornerNode hmesh barriers
    ⟨((hmesh.interiorPartner p).1, partnerVertex hmesh hp (endIdx p.2) (endIdx_ne p.2)),
     (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1⟩

theorem insideStartNode_def (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    insideStartNode hmesh barriers p hp = cornerNode hmesh barriers
      ⟨(p.1, startIdx p.2), (mem_interiorMeshFacets_iff.mp hp).1⟩ := by rfl

theorem insideEndNode_def (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    insideEndNode hmesh barriers p hp = cornerNode hmesh barriers
      ⟨(p.1, endIdx p.2), (mem_interiorMeshFacets_iff.mp hp).1⟩ := by rfl

theorem outsideStartNode_def (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    outsideStartNode hmesh barriers p hp = cornerNode hmesh barriers
      ⟨((hmesh.interiorPartner p).1, partnerVertex hmesh hp (startIdx p.2) (startIdx_ne p.2)),
       (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1⟩ := by rfl

theorem outsideEndNode_def (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    outsideEndNode hmesh barriers p hp = cornerNode hmesh barriers
      ⟨((hmesh.interiorPartner p).1, partnerVertex hmesh hp (endIdx p.2) (endIdx_ne p.2)),
       (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1⟩ := by rfl

@[simp]
theorem nodePoint_insideStartNode (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    nodePoint hmesh barriers (insideStartNode hmesh barriers p hp) = edgeStart p.1 p.2 := by
  simp [insideStartNode_def]

@[simp]
theorem nodePoint_insideEndNode (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    nodePoint hmesh barriers (insideEndNode hmesh barriers p hp) = edgeEnd p.1 p.2 := by
  simp [insideEndNode_def]

@[simp]
theorem nodePoint_outsideStartNode (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    nodePoint hmesh barriers (outsideStartNode hmesh barriers p hp) = edgeStart p.1 p.2 := by
  simp [outsideStartNode_def]

@[simp]
theorem nodePoint_outsideEndNode (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    nodePoint hmesh barriers (outsideEndNode hmesh barriers p hp) = edgeEnd p.1 p.2 := by
  simp [outsideEndNode_def]

/-- The inside start and end extended nodes of an interior facet are distinct. -/
theorem insideStartNode_ne_insideEndNode (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    insideStartNode hmesh barriers p hp ≠ insideEndNode hmesh barriers p hp :=
  fun h ↦ startIdx_ne_endIdx p.2 (cornerNode_inj_on_triangle hmesh barriers _ h)

/-- Across a non-barrier interior facet, the outside and inside start nodes coincide. -/
theorem outsideStartNode_eq_insideStartNode_of_notMem {p : Tri2 × Fin 3}
    (hp : p ∈ interiorMeshFacets Ω mesh) (hnb : p ∉ barriers) :
    outsideStartNode hmesh barriers p hp = insideStartNode hmesh barriers p hp :=
  (cornerNode_eq_of_nonBarrier_edge hmesh barriers hp hnb (startIdx p.2) (startIdx_ne p.2)).symm

/-- Across a non-barrier interior facet, the outside and inside end nodes coincide. -/
theorem outsideEndNode_eq_insideEndNode_of_notMem {p : Tri2 × Fin 3}
    (hp : p ∈ interiorMeshFacets Ω mesh) (hnb : p ∉ barriers) :
    outsideEndNode hmesh barriers p hp = insideEndNode hmesh barriers p hp :=
  (cornerNode_eq_of_nonBarrier_edge hmesh barriers hp hnb (endIdx p.2) (endIdx_ne p.2)).symm

/-- Passing to the partner interior facet swaps inside/outside nodes while either preserving or
reversing start/end endpoint ordering. -/
theorem partner_start_end_cases {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh) :
    let q := hmesh.interiorPartner p; let hq := (hmesh.interiorPartner_spec hp).1
    (insideStartNode hmesh barriers q hq = outsideStartNode hmesh barriers p hp ∧
     insideEndNode hmesh barriers q hq = outsideEndNode hmesh barriers p hp ∧
     outsideStartNode hmesh barriers q hq = insideStartNode hmesh barriers p hp ∧
     outsideEndNode hmesh barriers q hq = insideEndNode hmesh barriers p hp) ∨
    (insideStartNode hmesh barriers q hq = outsideEndNode hmesh barriers p hp ∧
     insideEndNode hmesh barriers q hq = outsideStartNode hmesh barriers p hp ∧
     outsideStartNode hmesh barriers q hq = insideEndNode hmesh barriers p hp ∧
     outsideEndNode hmesh barriers q hq = insideStartNode hmesh barriers p hp) := by
  dsimp only; set q := hmesh.interiorPartner p; have hq := (hmesh.interiorPartner_spec hp).1
  have hinv : (hmesh.interiorPartner q).1 = p.1 :=
    congrArg Prod.fst (hmesh.interiorPartner_interiorPartner hp)
  have hout : ∀ (k : Fin 3) (hk : k ≠ p.2) (k' : Fin 3) (hk' : k' ≠ q.2),
      partnerVertex hmesh hp k hk = k' →
      cornerNode hmesh barriers ⟨((hmesh.interiorPartner q).1, partnerVertex hmesh hq k' hk'),
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hq).1).1⟩ =
      cornerNode hmesh barriers ⟨(p.1, k), (mem_interiorMeshFacets_iff.mp hp).1⟩ :=
    fun k hk k' hk' heq ↦ congrArg (cornerNode hmesh barriers) (Subtype.ext (Prod.ext hinv (by
      have := partnerVertex_involutive hmesh hp k hk; subst heq; exact this)))
  rcases partnerVertex_start_end_cases hmesh hp with ⟨hs, he⟩ | ⟨hs, he⟩
  · exact Or.inl ⟨by rw [insideStartNode_def, outsideStartNode_def]; simp [hs],
      by rw [insideEndNode_def, outsideEndNode_def]; simp [he],
      by rw [outsideStartNode_def, insideStartNode_def]; exact hout _ _ _ _ hs,
      by rw [outsideEndNode_def, insideEndNode_def]; exact hout _ _ _ _ he⟩
  · exact Or.inr ⟨by rw [insideStartNode_def, outsideEndNode_def]; simp [he],
      by rw [insideEndNode_def, outsideStartNode_def]; simp [hs],
      by rw [outsideStartNode_def, insideEndNode_def]; exact hout _ _ _ _ he,
      by rw [outsideEndNode_def, insideStartNode_def]; exact hout _ _ _ _ hs⟩

/-- Nodal jump `v⁺ - v⁻` at the start endpoint of interior facet `p` (outside minus inside). -/
def jumpStart (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (v : ExtendedNode hmesh barriers → ℝ) : ℝ :=
  v (outsideStartNode hmesh barriers p hp) - v (insideStartNode hmesh barriers p hp)

/-- Nodal jump `v⁺ - v⁻` at the end endpoint of interior facet `p` (outside minus inside). -/
def jumpEnd (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (v : ExtendedNode hmesh barriers → ℝ) : ℝ :=
  v (outsideEndNode hmesh barriers p hp) - v (insideEndNode hmesh barriers p hp)

theorem jumpStart_def (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (v : ExtendedNode hmesh barriers → ℝ) : jumpStart hmesh barriers p hp v =
      v (outsideStartNode hmesh barriers p hp) - v (insideStartNode hmesh barriers p hp) := by rfl

theorem jumpEnd_def (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (v : ExtendedNode hmesh barriers → ℝ) : jumpEnd hmesh barriers p hp v =
      v (outsideEndNode hmesh barriers p hp) - v (insideEndNode hmesh barriers p hp) := by rfl

@[simp] theorem jumpStart_zero (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    jumpStart hmesh barriers p hp 0 = 0 := by simp [jumpStart_def]

@[simp] theorem jumpEnd_zero (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) :
    jumpEnd hmesh barriers p hp 0 = 0 := by simp [jumpEnd_def]

@[simp] theorem jumpStart_add (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (u v : ExtendedNode hmesh barriers → ℝ) : jumpStart hmesh barriers p hp (u + v) =
      jumpStart hmesh barriers p hp u + jumpStart hmesh barriers p hp v := by
  simp [jumpStart_def]; ring

@[simp] theorem jumpEnd_add (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (u v : ExtendedNode hmesh barriers → ℝ) : jumpEnd hmesh barriers p hp (u + v) =
      jumpEnd hmesh barriers p hp u + jumpEnd hmesh barriers p hp v := by
  simp [jumpEnd_def]; ring

@[simp] theorem jumpStart_smul (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (c : ℝ) (v : ExtendedNode hmesh barriers → ℝ) :
    jumpStart hmesh barriers p hp (c • v) = c * jumpStart hmesh barriers p hp v := by
  simp [jumpStart_def]; ring

@[simp] theorem jumpEnd_smul (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (c : ℝ) (v : ExtendedNode hmesh barriers → ℝ) :
    jumpEnd hmesh barriers p hp (c • v) = c * jumpEnd hmesh barriers p hp v := by
  simp [jumpEnd_def]; ring

@[simp] theorem jumpStart_const (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) (c : ℝ) :
    jumpStart hmesh barriers p hp (fun _ ↦ c) = 0 := by simp [jumpStart_def]

@[simp] theorem jumpEnd_const (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh) (c : ℝ) :
    jumpEnd hmesh barriers p hp (fun _ ↦ c) = 0 := by simp [jumpEnd_def]

/-- Start-endpoint jump of a Kronecker-delta Lagrange basis vector. -/
theorem jumpStart_lagrangeBasisVec (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (i : ExtendedNode hmesh barriers) :
    jumpStart hmesh barriers p hp (lagrangeBasisVec hmesh barriers i) =
      (if outsideStartNode hmesh barriers p hp = i then 1 else 0) -
        (if insideStartNode hmesh barriers p hp = i then 1 else 0) := by
  rw [jumpStart_def, lagrangeBasisVec_apply, lagrangeBasisVec_apply]

/-- End-endpoint jump of a Kronecker-delta Lagrange basis vector. -/
theorem jumpEnd_lagrangeBasisVec (p : Tri2 × Fin 3) (hp : p ∈ interiorMeshFacets Ω mesh)
    (i : ExtendedNode hmesh barriers) :
    jumpEnd hmesh barriers p hp (lagrangeBasisVec hmesh barriers i) =
      (if outsideEndNode hmesh barriers p hp = i then 1 else 0) -
        (if insideEndNode hmesh barriers p hp = i then 1 else 0) := by
  rw [jumpEnd_def, lagrangeBasisVec_apply, lagrangeBasisVec_apply]

/-- Across any non-barrier interior facet, the start-endpoint nodal jump vanishes. -/
theorem jumpStart_of_notMem_barriers {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (hnb : p ∉ barriers) (v : ExtendedNode hmesh barriers → ℝ) :
    jumpStart hmesh barriers p hp v = 0 := by
  rw [jumpStart_def, outsideStartNode_eq_insideStartNode_of_notMem hmesh barriers hp hnb,
    sub_self]

/-- Across any non-barrier interior facet, the end-endpoint nodal jump vanishes. -/
theorem jumpEnd_of_notMem_barriers {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (hnb : p ∉ barriers) (v : ExtendedNode hmesh barriers → ℝ) :
    jumpEnd hmesh barriers p hp v = 0 := by
  rw [jumpEnd_def, outsideEndNode_eq_insideEndNode_of_notMem hmesh barriers hp hnb, sub_self]

/-- Pointwise trace jump along a parametrized interior facet is linear in the endpoint jumps. -/
theorem cellAffine_partner_sub_edgeParam {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (v : ExtendedNode hmesh barriers → ℝ) (t : ℝ) :
    cellAffine hmesh barriers v (hmesh.interiorPartner p).1
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1
        (edgeParam p.1 p.2 t) -
      cellAffine hmesh barriers v p.1 (mem_interiorMeshFacets_iff.mp hp).1 (edgeParam p.1 p.2 t) =
      (1 - t) * jumpStart hmesh barriers p hp v + t * jumpEnd hmesh barriers p hp v := by
  rw [apply_edgeParam, apply_edgeParam]
  have hs1 : cellAffine hmesh barriers v p.1 (mem_interiorMeshFacets_iff.mp hp).1
      (edgeStart p.1 p.2) = v (insideStartNode hmesh barriers p hp) := by
    rw [← points_startIdx, cellAffine_apply_vertex]; rfl
  have he1 : cellAffine hmesh barriers v p.1 (mem_interiorMeshFacets_iff.mp hp).1
      (edgeEnd p.1 p.2) = v (insideEndNode hmesh barriers p hp) := by
    rw [← points_endIdx, cellAffine_apply_vertex]; rfl
  have hs2 : cellAffine hmesh barriers v (hmesh.interiorPartner p).1
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1 (edgeStart p.1 p.2) =
      v (outsideStartNode hmesh barriers p hp) := by
    rw [← points_startIdx, ← partnerVertex_point hmesh hp (startIdx p.2) (startIdx_ne p.2),
      cellAffine_apply_vertex]; rfl
  have he2 : cellAffine hmesh barriers v (hmesh.interiorPartner p).1
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1 (edgeEnd p.1 p.2) =
      v (outsideEndNode hmesh barriers p hp) := by
    rw [← points_endIdx, ← partnerVertex_point hmesh hp (endIdx p.2) (endIdx_ne p.2),
      cellAffine_apply_vertex]; rfl
  rw [hs1, he1, hs2, he2, jumpStart_def, jumpEnd_def]; ring

/-- Under `p ↦ interiorPartner p`, endpoint jumps for two nodal vectors negate simultaneously with
preserved or swapped endpoint order. -/
theorem jump_interiorPartner_cases_two {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    let q := hmesh.interiorPartner p; let hq := (hmesh.interiorPartner_spec hp).1
    (jumpStart hmesh barriers q hq u = -jumpStart hmesh barriers p hp u ∧
     jumpEnd hmesh barriers q hq u = -jumpEnd hmesh barriers p hp u ∧
     jumpStart hmesh barriers q hq v = -jumpStart hmesh barriers p hp v ∧
     jumpEnd hmesh barriers q hq v = -jumpEnd hmesh barriers p hp v) ∨
    (jumpStart hmesh barriers q hq u = -jumpEnd hmesh barriers p hp u ∧
     jumpEnd hmesh barriers q hq u = -jumpStart hmesh barriers p hp u ∧
     jumpStart hmesh barriers q hq v = -jumpEnd hmesh barriers p hp v ∧
     jumpEnd hmesh barriers q hq v = -jumpStart hmesh barriers p hp v) := by
  dsimp only
  rcases partner_start_end_cases hmesh barriers hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp only [jumpStart_def, jumpEnd_def, h1, h2, h3, h4]
  · exact Or.inl ⟨by ring, by ring, by ring, by ring⟩
  · exact Or.inr ⟨by ring, by ring, by ring, by ring⟩

/-- Under `p ↦ interiorPartner p`, endpoint jumps negate with preserved or swapped order. -/
theorem jump_interiorPartner_cases {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (v : ExtendedNode hmesh barriers → ℝ) :
    let q := hmesh.interiorPartner p; let hq := (hmesh.interiorPartner_spec hp).1
    (jumpStart hmesh barriers q hq v = -jumpStart hmesh barriers p hp v ∧
     jumpEnd hmesh barriers q hq v = -jumpEnd hmesh barriers p hp v) ∨
    (jumpStart hmesh barriers q hq v = -jumpEnd hmesh barriers p hp v ∧
     jumpEnd hmesh barriers q hq v = -jumpStart hmesh barriers p hp v) := by
  dsimp only
  rcases jump_interiorPartner_cases_two hmesh barriers hp v v with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-- The sum of squared endpoint jumps is invariant under `p ↦ interiorPartner p`. -/
theorem jumpStart_sq_add_jumpEnd_sq_interiorPartner {p : Tri2 × Fin 3}
    (hp : p ∈ interiorMeshFacets Ω mesh) (v : ExtendedNode hmesh barriers → ℝ) :
    jumpStart hmesh barriers (hmesh.interiorPartner p) (hmesh.interiorPartner_spec hp).1 v ^ 2 +
      jumpEnd hmesh barriers (hmesh.interiorPartner p) (hmesh.interiorPartner_spec hp).1 v ^ 2 =
      jumpStart hmesh barriers p hp v ^ 2 + jumpEnd hmesh barriers p hp v ^ 2 := by
  rcases jump_interiorPartner_cases hmesh barriers hp v with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] <;> ring

/-- The squared sum of endpoint jumps is invariant under `p ↦ interiorPartner p`. -/
theorem jumpStart_add_jumpEnd_sq_interiorPartner {p : Tri2 × Fin 3}
    (hp : p ∈ interiorMeshFacets Ω mesh) (v : ExtendedNode hmesh barriers → ℝ) :
    (jumpStart hmesh barriers (hmesh.interiorPartner p) (hmesh.interiorPartner_spec hp).1 v +
      jumpEnd hmesh barriers (hmesh.interiorPartner p) (hmesh.interiorPartner_spec hp).1 v) ^ 2 =
      (jumpStart hmesh barriers p hp v + jumpEnd hmesh barriers p hp v) ^ 2 := by
  rcases jump_interiorPartner_cases hmesh barriers hp v with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] <;> ring

/-- The barrier-jump bilinear form is invariant under `p ↦ interiorPartner p`. -/
theorem jumpBilin_interiorPartner {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    let q := hmesh.interiorPartner p; let hq := (hmesh.interiorPartner_spec hp).1
    (3 / 8 : ℝ) * (jumpStart hmesh barriers q hq u * jumpStart hmesh barriers q hq v +
        jumpEnd hmesh barriers q hq u * jumpEnd hmesh barriers q hq v) +
      (1 / 8 : ℝ) * (jumpStart hmesh barriers q hq u * jumpEnd hmesh barriers q hq v +
        jumpEnd hmesh barriers q hq u * jumpStart hmesh barriers q hq v) =
    (3 / 8 : ℝ) * (jumpStart hmesh barriers p hp u * jumpStart hmesh barriers p hp v +
        jumpEnd hmesh barriers p hp u * jumpEnd hmesh barriers p hp v) +
      (1 / 8 : ℝ) * (jumpStart hmesh barriers p hp u * jumpEnd hmesh barriers p hp v +
        jumpEnd hmesh barriers p hp u * jumpStart hmesh barriers p hp v) := by
  dsimp only
  rcases jump_interiorPartner_cases_two hmesh barriers hp u v with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4] <;> ring

/-- Sum-of-squares decomposition of the diagonal barrier-jump quadratic form. -/
theorem jumpQuad_eq_sum_squares {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (v : ExtendedNode hmesh barriers → ℝ) :
    (3 / 8 : ℝ) * (jumpStart hmesh barriers p hp v * jumpStart hmesh barriers p hp v +
        jumpEnd hmesh barriers p hp v * jumpEnd hmesh barriers p hp v) +
      (1 / 8 : ℝ) * (jumpStart hmesh barriers p hp v * jumpEnd hmesh barriers p hp v +
        jumpEnd hmesh barriers p hp v * jumpStart hmesh barriers p hp v) =
    (1 / 8 : ℝ) * (2 * jumpStart hmesh barriers p hp v ^ 2 +
        2 * jumpEnd hmesh barriers p hp v ^ 2 +
        (jumpStart hmesh barriers p hp v + jumpEnd hmesh barriers p hp v) ^ 2) := by ring

end BarrierEdgeJumps

end Papers.arxiv_2404_18338

end

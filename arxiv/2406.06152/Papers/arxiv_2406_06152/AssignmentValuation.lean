module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06152.MNaturalConcave

/-!
# Multi-Unit Assignment Valuations (`arXiv:2406.06152`, Section 2.5)

Formalizes the unit-triangle counting identity, Minkowski sums of tight two-dimensional
$M^\natural$-convex sets, bivariate multi-unit assignment valuations (Section 2.5), and the exact
Minkowski-sum decomposition of maximizer sets $D_f(p) = \sum_{i \in V} D_i(p)$:

- **Unit-triangle counting identity**: for every tight hexagon `b`,
  $\#\{\triangle^\nabla \subseteq H(b)\} - \#\{\triangle^\Delta \subseteq H(b)\}
    = b.\mathrm{typeIndex}$ (`card_lowerTriAnchors_sub_upperTriAnchors_eq_typeIndex`).
- **Minkowski sums of tight hexagons**: `HexagonBounds.add`, `sumBounds`,
  `mem_hexagonFinset_add_iff`, `mem_hexagonFinset_sumBounds_iff`.
- **Multi-unit assignment valuations** (Equation (2)): `AssignmentRep`, `AssignmentRep.valuation`,
  `IsAssignmentValuation`, `AssignmentRep.valuation_zero`.
- **Maximizer decomposition**: for any representation $R = (G, w, \varphi)$ and slope $p \in
  \mathbb{R}^2$,
  $D_f(p) = \sum_{i \in V} D_i(p)$ (`AssignmentRep.maximizerFinset_eq_sumBounds`),
  $\max_{x \in T_\Phi} (f(x) - \langle p, x \rangle) = \sum_{i \in V} \varphi(i) \max(0, w_1(i) -
  p_1, w_2(i) - p_2)$ (`AssignmentRep.max_tiltedVal_eq_sum_agentMaxGain`), and
  $\mathrm{setTypeIndex}(D_f(p)) = \sum_{i : w(i) = p} \varphi(i)$
  (`AssignmentRep.setTypeIndex_maximizerFinset`).
-/

public section

namespace Papers.arxiv_2406_06152

/-! ### Unit-Triangle Counting Identity -/

/-- Anchor points `(a, b)` of lower-left unit triangles $\triangle^\nabla(a, b) \subseteq S$. -/
def lowerTriAnchors (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.filter fun p ↦ lowerTri p.1 p.2 ⊆ S

lemma lowerTriAnchors_def (S : Finset (ℤ × ℤ)) :
    lowerTriAnchors S = S.filter fun p ↦ lowerTri p.1 p.2 ⊆ S := by rfl

@[simp] lemma mem_lowerTriAnchors_iff {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ lowerTriAnchors S ↔ lowerTri p.1 p.2 ⊆ S := by
  simp only [lowerTriAnchors, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact (lowerTri_subset_iff.mp h).1

/-- Anchor points `(a, b)` of upper-right unit triangles $\triangle^\Delta(a, b) \subseteq S$. -/
def upperTriAnchors (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S.image fun p ↦ (p.1 - 1, p.2)).filter fun p ↦ upperTri p.1 p.2 ⊆ S

lemma upperTriAnchors_def (S : Finset (ℤ × ℤ)) :
    upperTriAnchors S =
      (S.image fun p ↦ (p.1 - 1, p.2)).filter fun p ↦ upperTri p.1 p.2 ⊆ S := by rfl

@[simp] lemma mem_upperTriAnchors_iff {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ upperTriAnchors S ↔ upperTri p.1 p.2 ⊆ S := by
  simp only [upperTriAnchors, Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
  intro h
  refine ⟨(p.1 + 1, p.2), (upperTri_subset_iff.mp h).2.1, ?_⟩
  ext <;> simp

private lemma card_sdiff_sub_card_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A.card : ℤ) - (B.card : ℤ) = ((A \ B).card : ℤ) - ((B \ A).card : ℤ) := by
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

/-- For any tight hexagon bounds `b`, the signed count of elementary unit triangles in
`hexagonFinset b` equals `b.typeIndex`. -/
theorem card_lowerTriAnchors_sub_upperTriAnchors_eq_typeIndex {b : HexagonBounds}
    (hb : IsTightHexagonBounds b) :
    ((lowerTriAnchors (hexagonFinset b)).card : ℤ) -
      ((upperTriAnchors (hexagonFinset b)).card : ℤ) = b.typeIndex := by
  rw [card_sdiff_sub_card_sdiff, HexagonBounds.typeIndex_def]
  rw [isTightHexagonBounds_def] at hb
  by_cases hdeg : b.lam0 = b.mu0
  · have hL : lowerTriAnchors (hexagonFinset b) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_lowerTriAnchors_iff, lowerTri_subset_hexagonFinset_iff] at hp
      omega
    have hU : upperTriAnchors (hexagonFinset b) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_upperTriAnchors_iff, upperTri_subset_hexagonFinset_iff] at hp
      omega
    rw [hL, hU]
    simp only [Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, sub_self]
    omega
  · have hlt : b.lam0 ≤ b.mu0 - 1 := by omega
    have hLU : lowerTriAnchors (hexagonFinset b) \ upperTriAnchors (hexagonFinset b) =
        (Finset.Icc (b.mu0 - b.mu2) (b.mu1 - 1)).image fun x ↦ (x, b.mu0 - 1 - x) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_sdiff, mem_lowerTriAnchors_iff, mem_upperTriAnchors_iff,
        lowerTri_subset_hexagonFinset_iff, upperTri_subset_hexagonFinset_iff, Finset.mem_image,
        Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · intro ⟨h1, h2⟩
        have hsum : x + y = b.mu0 - 1 := by omega
        exact ⟨x, ⟨by omega, by omega⟩, rfl, by omega⟩
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl, rfl⟩
        refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
        omega
    have hUL : upperTriAnchors (hexagonFinset b) \ lowerTriAnchors (hexagonFinset b) =
        (Finset.Icc b.lam1 (b.lam0 - 1 - b.lam2)).image fun x ↦ (x, b.lam0 - 1 - x) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_sdiff, mem_lowerTriAnchors_iff, mem_upperTriAnchors_iff,
        lowerTri_subset_hexagonFinset_iff, upperTri_subset_hexagonFinset_iff, Finset.mem_image,
        Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · intro ⟨h1, h2⟩
        have hsum : x + y = b.lam0 - 1 := by omega
        exact ⟨x, ⟨by omega, by omega⟩, rfl, by omega⟩
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl, rfl⟩
        refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
        omega
    have hinj1 : Function.Injective fun x : ℤ ↦ (x, b.mu0 - 1 - x) :=
      fun _ _ h ↦ (Prod.mk.inj h).1
    have hinj2 : Function.Injective fun x : ℤ ↦ (x, b.lam0 - 1 - x) :=
      fun _ _ h ↦ (Prod.mk.inj h).1
    rw [hLU, hUL, Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      Int.card_Icc, Int.card_Icc]
    have h1 : 0 ≤ (b.mu1 - 1) + 1 - (b.mu0 - b.mu2) := by omega
    have h2 : 0 ≤ (b.lam0 - 1 - b.lam2) + 1 - b.lam1 := by omega
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    ring

/-- For any nonempty finite two-dimensional $M^\natural$-convex set `S`, the signed count of
elementary unit triangles in `S` equals `setTypeIndex S`. -/
theorem card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex {S : Finset (ℤ × ℤ)}
    (hS : S.Nonempty) (hm : IsMNaturalConvexSet2D (S : Set (ℤ × ℤ))) :
    ((lowerTriAnchors S).card : ℤ) - ((upperTriAnchors S).card : ℤ) = setTypeIndex S := by
  have heq : S = hexagonFinset (tightBounds S hS) := eq_hexagonFinset_tightBounds hS hm
  have htight := isTightHexagonBounds_tightBounds hS
  have hL := card_lowerTriAnchors_sub_upperTriAnchors_eq_typeIndex htight
  have hT := setTypeIndex_hexagonFinset htight
  rw [← heq] at hL hT
  rw [hL, ← hT]

/-! ### Minkowski Sums of Tight Hexagon Bounds -/

/-- Zero hexagon bounds representing the singleton `{(0, 0)}`. -/
def HexagonBounds.zero : HexagonBounds := ⟨0, 0, 0, 0, 0, 0⟩

/-- Componentwise sum of two hexagon bounds (corresponding to Minkowski sum of hexagons). -/
def HexagonBounds.add (b₁ b₂ : HexagonBounds) : HexagonBounds where
  lam1 := b₁.lam1 + b₂.lam1
  mu1 := b₁.mu1 + b₂.mu1
  lam2 := b₁.lam2 + b₂.lam2
  mu2 := b₁.mu2 + b₂.mu2
  lam0 := b₁.lam0 + b₂.lam0
  mu0 := b₁.mu0 + b₂.mu0

lemma isTightHexagonBounds_zero : IsTightHexagonBounds HexagonBounds.zero := by
  rw [isTightHexagonBounds_def]
  simp [HexagonBounds.zero]

lemma isTightHexagonBounds_add {b₁ b₂ : HexagonBounds}
    (h₁ : IsTightHexagonBounds b₁) (h₂ : IsTightHexagonBounds b₂) :
    IsTightHexagonBounds (b₁.add b₂) := by
  rw [isTightHexagonBounds_def] at h₁ h₂ ⊢
  simp only [HexagonBounds.add]
  omega

@[simp] lemma HexagonBounds.typeIndex_zero : HexagonBounds.zero.typeIndex = 0 := by
  rw [HexagonBounds.typeIndex_def]
  simp [HexagonBounds.zero]

@[simp] lemma HexagonBounds.typeIndex_add (b₁ b₂ : HexagonBounds) :
    (b₁.add b₂).typeIndex = b₁.typeIndex + b₂.typeIndex := by
  simp only [HexagonBounds.typeIndex_def, HexagonBounds.add]
  ring

@[simp] lemma hexagonFinset_zero : hexagonFinset HexagonBounds.zero = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [mem_hexagonFinset_iff, HexagonBounds.zero, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Minkowski sum theorem for two tight hexagons: `hexagonFinset (b₁.add b₂)` is the exact
Minkowski sum of `hexagonFinset b₁` and `hexagonFinset b₂`. -/
theorem mem_hexagonFinset_add_iff {b₁ b₂ : HexagonBounds}
    (h₁ : IsTightHexagonBounds b₁) (h₂ : IsTightHexagonBounds b₂) (x : ℤ × ℤ) :
    x ∈ hexagonFinset (b₁.add b₂) ↔
      ∃ y ∈ hexagonFinset b₁, ∃ z ∈ hexagonFinset b₂, (y.1 + z.1, y.2 + z.2) = x := by
  rw [isTightHexagonBounds_def] at h₁ h₂
  constructor
  · intro hx
    rw [mem_hexagonFinset_iff] at hx
    simp only [HexagonBounds.add] at hx
    let L1 : ℤ := max b₁.lam1 (x.1 - b₂.mu1)
    let U1 : ℤ := min b₁.mu1 (x.1 - b₂.lam1)
    let L2 : ℤ := max b₁.lam2 (x.2 - b₂.mu2)
    let U2 : ℤ := min b₁.mu2 (x.2 - b₂.lam2)
    let L0 : ℤ := max b₁.lam0 (x.1 + x.2 - b₂.mu0)
    let U0 : ℤ := min b₁.mu0 (x.1 + x.2 - b₂.lam0)
    have hLU1 : L1 ≤ U1 := by omega
    have hLU2 : L2 ≤ U2 := by omega
    have hLU0 : L0 ≤ U0 := by omega
    have hLLU : L1 + L2 ≤ U0 := by omega
    have hLUU : L0 ≤ U1 + U2 := by omega
    let s : ℤ := max L0 (L1 + L2)
    have hs1 : L0 ≤ s := le_max_left _ _
    have hs2 : s ≤ U0 := max_le hLU0 hLLU
    have hs3 : L1 + L2 ≤ s := le_max_right _ _
    have hs4 : s ≤ U1 + U2 := max_le hLUU (add_le_add hLU1 hLU2)
    let y1 : ℤ := min U1 (s - L2)
    let y2 : ℤ := s - y1
    refine ⟨(y1, y2), ?_, (x.1 - y1, x.2 - y2), ?_, ?_⟩
    · rw [mem_hexagonFinset_iff]; omega
    · rw [mem_hexagonFinset_iff]; omega
    · ext <;> ring
  · rintro ⟨y, hy, z, hz, rfl⟩
    rw [mem_hexagonFinset_iff] at hy hz ⊢
    simp only [HexagonBounds.add]
    omega

/-- Finite sum of a family of hexagon bounds over a `Finset`. -/
def sumBounds {ι : Type*} (s : Finset ι) (b : ι → HexagonBounds) : HexagonBounds where
  lam1 := ∑ i ∈ s, (b i).lam1
  mu1 := ∑ i ∈ s, (b i).mu1
  lam2 := ∑ i ∈ s, (b i).lam2
  mu2 := ∑ i ∈ s, (b i).mu2
  lam0 := ∑ i ∈ s, (b i).lam0
  mu0 := ∑ i ∈ s, (b i).mu0

lemma sumBounds_empty {ι : Type*} (b : ι → HexagonBounds) :
    sumBounds (∅ : Finset ι) b = HexagonBounds.zero := by
  simp [sumBounds, HexagonBounds.zero]

lemma sumBounds_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (b : ι → HexagonBounds) :
    sumBounds (insert i s) b = (b i).add (sumBounds s b) := by
  simp [sumBounds, HexagonBounds.add, Finset.sum_insert hi]

theorem isTightHexagonBounds_sumBounds {ι : Type*} (s : Finset ι)
    (b : ι → HexagonBounds) (hb : ∀ i ∈ s, IsTightHexagonBounds (b i)) :
    IsTightHexagonBounds (sumBounds s b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sumBounds_empty]
    exact isTightHexagonBounds_zero
  | @insert a s ha ih =>
    rw [sumBounds_insert ha]
    exact isTightHexagonBounds_add (hb a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))

theorem typeIndex_sumBounds {ι : Type*} (s : Finset ι) (b : ι → HexagonBounds) :
    (sumBounds s b).typeIndex = ∑ i ∈ s, (b i).typeIndex := by
  simp only [HexagonBounds.typeIndex_def, sumBounds, Finset.sum_sub_distrib]

/-- Finite Minkowski sum theorem for tight hexagons. -/
theorem mem_hexagonFinset_sumBounds_iff {ι : Type*} (s : Finset ι)
    (b : ι → HexagonBounds) (hb : ∀ i ∈ s, IsTightHexagonBounds (b i)) (x : ℤ × ℤ) :
    x ∈ hexagonFinset (sumBounds s b) ↔
      ∃ y : ι → ℤ × ℤ,
        (∀ i ∈ s, y i ∈ hexagonFinset (b i)) ∧
        (∑ i ∈ s, (y i).1, ∑ i ∈ s, (y i).2) = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [sumBounds_empty, hexagonFinset_zero]
    simp only [Finset.mem_singleton, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      Finset.sum_empty, true_and, exists_const]
    exact eq_comm
  | @insert a s ha ih =>
    rw [sumBounds_insert ha]
    have hba := hb a (Finset.mem_insert_self a s)
    have hbs : ∀ i ∈ s, IsTightHexagonBounds (b i) :=
      fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    rw [mem_hexagonFinset_add_iff hba (isTightHexagonBounds_sumBounds s b hbs)]
    constructor
    · rintro ⟨ya, hya, zs, hzs, hxy⟩
      obtain ⟨ys, hys, hsum⟩ := (ih hbs zs).mp hzs
      refine ⟨fun i ↦ if i = a then ya else ys i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using hya
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simpa [hne] using hys i his
      · rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hs1 : (∑ i ∈ s, (if i = a then ya else ys i).1) = ∑ i ∈ s, (ys i).1 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
            simp [hne]
        have hs2 : (∑ i ∈ s, (if i = a then ya else ys i).2) = ∑ i ∈ s, (ys i).2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
            simp [hne]
        simp only [↓reduceIte, hs1, hs2]
        rw [Prod.ext_iff] at hsum hxy
        exact Prod.ext (by linarith [hsum.1, hxy.1]) (by linarith [hsum.2, hxy.2])
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y a, hy a (Finset.mem_insert_self a s),
        (∑ i ∈ s, (y i).1, ∑ i ∈ s, (y i).2), ?_, ?_⟩
      · exact (ih hbs _).mpr ⟨y, fun i hi ↦ hy i (Finset.mem_insert_of_mem hi), rfl⟩
      · rw [Finset.sum_insert ha, Finset.sum_insert ha]

/-- If one summand in a finite Minkowski sum of tight hexagons is two-dimensional, then the
Minkowski sum is two-dimensional. -/
theorem isTwoDimensional_sumBounds_of_mem {ι : Type*} (s : Finset ι)
    (b : ι → HexagonBounds) (hb : ∀ i ∈ s, IsTightHexagonBounds (b i))
    {i₀ : ι} (hi₀ : i₀ ∈ s) (h2d : IsTwoDimensional (hexagonFinset (b i₀))) :
    IsTwoDimensional (hexagonFinset (sumBounds s b)) := by
  have htsum := isTightHexagonBounds_sumBounds s b hb
  rw [isTwoDimensional_hexagonFinset_iff htsum]
  rw [isTwoDimensional_hexagonFinset_iff (hb i₀ hi₀)] at h2d
  have hle : ∀ i ∈ s,
      (b i).lam1 ≤ (b i).mu1 ∧ (b i).lam2 ≤ (b i).mu2 ∧ (b i).lam0 ≤ (b i).mu0 := fun i hi ↦ by
    have hti := hb i hi
    rw [isTightHexagonBounds_def] at hti
    exact ⟨hti.1, hti.2.1, hti.2.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_lt_sum (fun i hi ↦ (hle i hi).1) ⟨i₀, hi₀, h2d.1⟩
  · exact Finset.sum_lt_sum (fun i hi ↦ (hle i hi).2.1) ⟨i₀, hi₀, h2d.2.1⟩
  · exact Finset.sum_lt_sum (fun i hi ↦ (hle i hi).2.2) ⟨i₀, hi₀, h2d.2.2⟩

/-! ### Section 2.5: Multi-Unit Assignment Valuations -/

/-- A bipartite market representation $(G, w, \varphi)$ of a bivariate multi-unit assignment
valuation (Section 2.5, line 272): agents $V = [n]$, edge weights $w : V \times \{1, 2\} \to
\mathbb{R}$, and strictly positive integer supplies $\varphi : V \to \mathbb{Z}_{> 0}$. -/
structure AssignmentRep where
  /-- Number of agents $n = |V|$. -/
  numAgents : ℕ
  /-- Edge weights $(w(i, 1), w(i, 2)) \in \mathbb{R}^2$ for each agent $i \in V$. -/
  weights : Fin numAgents → ℝ × ℝ
  /-- Strictly positive integer supply $\varphi(i) \in \mathbb{Z}_{> 0}$ for each agent $i$. -/
  supply : Fin numAgents → ℕ
  /-- Strict positivity of every agent's supply. -/
  supply_pos : ∀ i : Fin numAgents, 0 < supply i

/-- Total supply $\Phi = \sum_{i \in V} \varphi(i)$. -/
def AssignmentRep.totalSupply (R : AssignmentRep) : ℕ :=
  ∑ i : Fin R.numAgents, R.supply i

lemma AssignmentRep.totalSupply_def (R : AssignmentRep) :
    R.totalSupply = ∑ i : Fin R.numAgents, R.supply i := by rfl

/-- Feasibility of a nonnegative integer allocation $y : V \to \mathbb{Z}_{\ge 0}^2$ for demand
vector $x \in \mathbb{Z}^2$ (Equation (2), lines 274–276). -/
def AssignmentRep.IsFeasibleAlloc (R : AssignmentRep) (x : ℤ × ℤ)
    (y : Fin R.numAgents → ℕ × ℕ) : Prop :=
  (∑ i : Fin R.numAgents, ((y i).1 : ℤ)) = x.1 ∧
  (∑ i : Fin R.numAgents, ((y i).2 : ℤ)) = x.2 ∧
  ∀ i : Fin R.numAgents, (y i).1 + (y i).2 ≤ R.supply i

lemma AssignmentRep.isFeasibleAlloc_def (R : AssignmentRep) (x : ℤ × ℤ)
    (y : Fin R.numAgents → ℕ × ℕ) :
    R.IsFeasibleAlloc x y =
      ((∑ i : Fin R.numAgents, ((y i).1 : ℤ)) = x.1 ∧
       (∑ i : Fin R.numAgents, ((y i).2 : ℤ)) = x.2 ∧
       ∀ i : Fin R.numAgents, (y i).1 + (y i).2 ≤ R.supply i) := by rfl

/-- Total edge weight $\sum_{i \in V} (w(i, 1) y^1_i + w(i, 2) y^2_i)$ of an allocation $y$. -/
def AssignmentRep.allocWeight (R : AssignmentRep) (y : Fin R.numAgents → ℕ × ℕ) : ℝ :=
  ∑ i : Fin R.numAgents,
    ((R.weights i).1 * ((y i).1 : ℝ) + (R.weights i).2 * ((y i).2 : ℝ))

lemma AssignmentRep.allocWeight_def (R : AssignmentRep) (y : Fin R.numAgents → ℕ × ℕ) :
    R.allocWeight y =
      ∑ i : Fin R.numAgents,
        ((R.weights i).1 * ((y i).1 : ℝ) + (R.weights i).2 * ((y i).2 : ℝ)) := by rfl

/-- Finite set of all feasible allocations for demand vector $x \in \mathbb{Z}^2$. -/
def AssignmentRep.feasibleAllocsFinset (R : AssignmentRep) (x : ℤ × ℤ) :
    Finset (Fin R.numAgents → ℕ × ℕ) :=
  (Fintype.piFinset fun i : Fin R.numAgents ↦
      Finset.range (R.supply i + 1) ×ˢ Finset.range (R.supply i + 1)).filter
    fun y ↦
      (∑ i : Fin R.numAgents, ((y i).1 : ℤ)) = x.1 ∧
      (∑ i : Fin R.numAgents, ((y i).2 : ℤ)) = x.2 ∧
      ∀ i : Fin R.numAgents, (y i).1 + (y i).2 ≤ R.supply i

@[simp] lemma AssignmentRep.mem_feasibleAllocsFinset_iff (R : AssignmentRep) (x : ℤ × ℤ)
    (y : Fin R.numAgents → ℕ × ℕ) :
    y ∈ R.feasibleAllocsFinset x ↔ R.IsFeasibleAlloc x y := by
  simp only [feasibleAllocsFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
    Finset.mem_range, IsFeasibleAlloc, and_iff_right_iff_imp]
  rintro ⟨_, _, hcap⟩ i
  have hi := hcap i
  omega

/-- A demand vector $x \in \mathbb{Z}^2$ admits a feasible allocation in $R$ if and only if
$x \in T_\Phi$ where $\Phi = \sum_{i \in V} \varphi(i)$. -/
theorem AssignmentRep.feasibleAllocsFinset_nonempty_iff (R : AssignmentRep) (x : ℤ × ℤ) :
    (R.feasibleAllocsFinset x).Nonempty ↔ x ∈ triangleGrid (R.totalSupply : ℤ) := by
  let b : Fin R.numAgents → HexagonBounds :=
    fun i ↦ ⟨0, (R.supply i : ℤ), 0, (R.supply i : ℤ), 0, (R.supply i : ℤ)⟩
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin R.numAgents)), IsTightHexagonBounds (b i) :=
    fun i _ ↦ isTightHexagonBounds_triangleGrid (Nat.cast_nonneg _)
  have hsum_eq : sumBounds Finset.univ b =
      ⟨0, (R.totalSupply : ℤ), 0, (R.totalSupply : ℤ), 0, (R.totalSupply : ℤ)⟩ := by
    simp [sumBounds, b, totalSupply]
  have hhex := mem_hexagonFinset_sumBounds_iff Finset.univ b hb x
  rw [hsum_eq, hexagonFinset_triangleBounds] at hhex
  rw [hhex]
  constructor
  · rintro ⟨y, hy⟩
    rw [mem_feasibleAllocsFinset_iff, isFeasibleAlloc_def] at hy
    refine ⟨fun i ↦ (((y i).1 : ℤ), ((y i).2 : ℤ)), fun i _ ↦ ?_, Prod.ext hy.1 hy.2.1⟩
    dsimp only [b]
    rw [hexagonFinset_triangleBounds, mem_triangleGrid_iff]
    have hcap := hy.2.2 i
    omega
  · rintro ⟨y, hy, hxy⟩
    have hy' : ∀ i : Fin R.numAgents,
        0 ≤ (y i).1 ∧ 0 ≤ (y i).2 ∧ (y i).1 + (y i).2 ≤ (R.supply i : ℤ) := fun i ↦ by
      have hi := hy i (Finset.mem_univ i)
      dsimp only [b] at hi
      rw [hexagonFinset_triangleBounds, mem_triangleGrid_iff] at hi
      exact hi
    let yNat : Fin R.numAgents → ℕ × ℕ := fun i ↦ ((y i).1.toNat, (y i).2.toNat)
    refine ⟨yNat, (mem_feasibleAllocsFinset_iff R x yNat).mpr ⟨?_, ?_, ?_⟩⟩
    · have h1 : (∑ i : Fin R.numAgents, ((yNat i).1 : ℤ)) = ∑ i : Fin R.numAgents, (y i).1 :=
        Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hy' i).1
      exact h1.trans (congrArg Prod.fst hxy)
    · have h2 : (∑ i : Fin R.numAgents, ((yNat i).2 : ℤ)) = ∑ i : Fin R.numAgents, (y i).2 :=
        Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hy' i).2.1
      exact h2.trans (congrArg Prod.snd hxy)
    · intro i
      have hi := hy' i
      dsimp only [yNat]
      omega

/-- The bivariate multi-unit assignment valuation $f : T_\Phi \to \mathbb{R}$ represented by
$R = (G, w, \varphi)$ (Equation (2), lines 273–278), set to $0$ outside $T_\Phi$. -/
noncomputable def AssignmentRep.valuation (R : AssignmentRep) (x : ℤ × ℤ) : ℝ :=
  if h : (R.feasibleAllocsFinset x).Nonempty then
    (R.feasibleAllocsFinset x).sup' h R.allocWeight
  else 0

theorem AssignmentRep.allocWeight_le_valuation (R : AssignmentRep) {x : ℤ × ℤ}
    {y : Fin R.numAgents → ℕ × ℕ} (hy : R.IsFeasibleAlloc x y) :
    R.allocWeight y ≤ R.valuation x := by
  have hmem : y ∈ R.feasibleAllocsFinset x := (R.mem_feasibleAllocsFinset_iff x y).mpr hy
  have hne : (R.feasibleAllocsFinset x).Nonempty := ⟨y, hmem⟩
  simp only [valuation, hne, ↓reduceDIte]
  exact Finset.le_sup' R.allocWeight hmem

theorem AssignmentRep.exists_optimal_alloc (R : AssignmentRep) {x : ℤ × ℤ}
    (hx : x ∈ triangleGrid (R.totalSupply : ℤ)) :
    ∃ y : Fin R.numAgents → ℕ × ℕ, R.IsFeasibleAlloc x y ∧ R.allocWeight y = R.valuation x := by
  have hne : (R.feasibleAllocsFinset x).Nonempty :=
    (R.feasibleAllocsFinset_nonempty_iff x).mpr hx
  obtain ⟨y, hy, hmax⟩ := (R.feasibleAllocsFinset x).exists_mem_eq_sup' hne R.allocWeight
  exact ⟨y, (R.mem_feasibleAllocsFinset_iff x y).mp hy,
    by simp only [valuation, hne, ↓reduceDIte, hmax]⟩

@[simp] theorem AssignmentRep.valuation_zero (R : AssignmentRep) :
    R.valuation (0, 0) = 0 := by
  have h0 : R.IsFeasibleAlloc (0, 0) (fun _ ↦ (0, 0)) := by
    simp [IsFeasibleAlloc]
  have hle := R.allocWeight_le_valuation h0
  have hmem0 : (0, 0) ∈ triangleGrid (R.totalSupply : ℤ) :=
    zero_mem_triangleGrid (Nat.cast_nonneg _)
  obtain ⟨y, hy, hyval⟩ := R.exists_optimal_alloc hmem0
  have hy_zero : ∀ i : Fin R.numAgents, y i = (0, 0) := fun i ↦ by
    have h1 : (∑ j : Fin R.numAgents, (y j).1 : ℕ) = 0 := by
      have h1' := hy.1
      rw [← Nat.cast_sum] at h1'
      exact Nat.cast_eq_zero.mp h1'
    have h2 : (∑ j : Fin R.numAgents, (y j).2 : ℕ) = 0 := by
      have h2' := hy.2.1
      rw [← Nat.cast_sum] at h2'
      exact Nat.cast_eq_zero.mp h2'
    have hi1 : (y i).1 = 0 := (Finset.sum_eq_zero_iff.mp h1) i (Finset.mem_univ i)
    have hi2 : (y i).2 = 0 := (Finset.sum_eq_zero_iff.mp h2) i (Finset.mem_univ i)
    exact Prod.ext hi1 hi2
  have hw0 : R.allocWeight y = 0 := by
    simp [allocWeight, hy_zero]
  linarith [hw0, hyval]

/-- Predicate asserting that $f : T_\Phi \to \mathbb{R}$ is a bivariate multi-unit assignment
valuation represented by some $(G, w, \varphi)$ with $\sum_{i \in V} \varphi(i) = \Phi$
(Section 2.5, line 279). -/
def IsAssignmentValuation (Φ : ℤ) (f : ℤ × ℤ → ℝ) : Prop :=
  ∃ R : AssignmentRep, (R.totalSupply : ℤ) = Φ ∧ ∀ x ∈ triangleGrid Φ, f x = R.valuation x

lemma isAssignmentValuation_def (Φ : ℤ) (f : ℤ × ℤ → ℝ) :
    IsAssignmentValuation Φ f =
      (∃ R : AssignmentRep, (R.totalSupply : ℤ) = Φ ∧
        ∀ x ∈ triangleGrid Φ, f x = R.valuation x) := by rfl

theorem IsAssignmentValuation.val_zero {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsAssignmentValuation Φ f) : f (0, 0) = 0 := by
  obtain ⟨R, hΦ, heq⟩ := hf
  have h0 : (0, 0) ∈ triangleGrid Φ := zero_mem_triangleGrid (hΦ ▸ Nat.cast_nonneg _)
  rw [heq (0, 0) h0, R.valuation_zero]

/-! ### Single-Agent and Multi-Agent Maximizer Decomposition -/

/-- Maximum per-unit tilted gain $\max(0, w_1 - p_1, w_2 - p_2)$ of an agent with weight `w`
under price/slope vector `p`. -/
def agentMaxGain (w p : ℝ × ℝ) : ℝ :=
  max 0 (max (w.1 - p.1) (w.2 - p.2))

lemma agentMaxGain_def (w p : ℝ × ℝ) :
    agentMaxGain w p = max 0 (max (w.1 - p.1) (w.2 - p.2)) := by rfl

lemma zero_le_agentMaxGain (w p : ℝ × ℝ) : 0 ≤ agentMaxGain w p :=
  le_max_left _ _

lemma sub_fst_le_agentMaxGain (w p : ℝ × ℝ) : w.1 - p.1 ≤ agentMaxGain w p :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma sub_snd_le_agentMaxGain (w p : ℝ × ℝ) : w.2 - p.2 ≤ agentMaxGain w p :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Exact tight hexagon bounds of a single agent's maximizer set $D_i(p) \subseteq T_\varphi$. -/
noncomputable def agentMaxBounds (w : ℝ × ℝ) (φ : ℕ) (p : ℝ × ℝ) : HexagonBounds :=
  let m := agentMaxGain w p
  if 0 < m then
    if w.1 - p.1 = m then
      if w.2 - p.2 = m then ⟨0, (φ : ℤ), 0, (φ : ℤ), (φ : ℤ), (φ : ℤ)⟩
      else ⟨(φ : ℤ), (φ : ℤ), 0, 0, (φ : ℤ), (φ : ℤ)⟩
    else ⟨0, 0, (φ : ℤ), (φ : ℤ), (φ : ℤ), (φ : ℤ)⟩
  else
    if w.1 - p.1 = 0 then
      if w.2 - p.2 = 0 then ⟨0, (φ : ℤ), 0, (φ : ℤ), 0, (φ : ℤ)⟩
      else ⟨0, (φ : ℤ), 0, 0, 0, (φ : ℤ)⟩
    else
      if w.2 - p.2 = 0 then ⟨0, 0, 0, (φ : ℤ), 0, (φ : ℤ)⟩
      else ⟨0, 0, 0, 0, 0, 0⟩

lemma isTightHexagonBounds_agentMaxBounds (w : ℝ × ℝ) (φ : ℕ) (p : ℝ × ℝ) :
    IsTightHexagonBounds (agentMaxBounds w φ p) := by
  rw [isTightHexagonBounds_def]
  dsimp only [agentMaxBounds]
  split_ifs <;> dsimp only <;> omega

theorem typeIndex_agentMaxBounds (w : ℝ × ℝ) (φ : ℕ) (p : ℝ × ℝ) :
    (agentMaxBounds w φ p).typeIndex = if p = w then (φ : ℤ) else 0 := by
  have hpw : p = w ↔ w.1 - p.1 = 0 ∧ w.2 - p.2 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩; ext <;> linarith
  have hm0 : 0 ≤ agentMaxGain w p := zero_le_agentMaxGain w p
  have hm1 : w.1 - p.1 ≤ agentMaxGain w p := sub_fst_le_agentMaxGain w p
  have hm2 : w.2 - p.2 ≤ agentMaxGain w p := sub_snd_le_agentMaxGain w p
  have hmax : agentMaxGain w p = 0 ∨ agentMaxGain w p = w.1 - p.1 ∨
      agentMaxGain w p = w.2 - p.2 := by
    rw [agentMaxGain_def]
    rcases max_choice 0 (max (w.1 - p.1) (w.2 - p.2)) with h | h
    · left; exact h
    · rcases max_choice (w.1 - p.1) (w.2 - p.2) with h' | h'
      · right; left; exact h.trans h'
      · right; right; exact h.trans h'
  rw [HexagonBounds.typeIndex_def]
  simp only [hpw]
  dsimp only [agentMaxBounds]
  split_ifs <;> dsimp only <;>
    first
    | omega
    | tauto
    | (exfalso; rcases hmax with h | h | h <;> linarith)

theorem isTwoDimensional_agentMaxBounds_of_eq (w : ℝ × ℝ) {φ : ℕ} (hφ : 0 < φ) :
    IsTwoDimensional (hexagonFinset (agentMaxBounds w φ w)) := by
  rw [isTwoDimensional_hexagonFinset_iff (isTightHexagonBounds_agentMaxBounds w φ w)]
  have hm : agentMaxGain w w = 0 := by simp [agentMaxGain]
  dsimp only [agentMaxBounds]
  simp only [hm, sub_self, lt_self_iff_false, ↓reduceIte]
  exact ⟨Nat.cast_pos.mpr hφ, Nat.cast_pos.mpr hφ, Nat.cast_pos.mpr hφ⟩

/-- Upper bound on a single agent's tilted contribution for any allocation `u ∈ T_φ`. -/
theorem agent_tilted_le (w p : ℝ × ℝ) (φ : ℕ) {u : ℤ × ℤ} (hu : u ∈ triangleGrid (φ : ℤ)) :
    (w.1 - p.1) * (u.1 : ℝ) + (w.2 - p.2) * (u.2 : ℝ) ≤ (φ : ℝ) * agentMaxGain w p := by
  rw [mem_triangleGrid_iff] at hu
  have hu1 : (0 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hu.1
  have hu2 : (0 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast hu.2.1
  have hu0 : (u.1 : ℝ) + (u.2 : ℝ) ≤ (φ : ℝ) := by exact_mod_cast hu.2.2
  have hm0 : 0 ≤ agentMaxGain w p := zero_le_agentMaxGain w p
  have hm1 : w.1 - p.1 ≤ agentMaxGain w p := sub_fst_le_agentMaxGain w p
  have hm2 : w.2 - p.2 ≤ agentMaxGain w p := sub_snd_le_agentMaxGain w p
  nlinarith

/-- Characterization of a single agent's maximizer set `hexagonFinset (agentMaxBounds w φ p)`. -/
theorem mem_hexagonFinset_agentMaxBounds_iff (w p : ℝ × ℝ) (φ : ℕ) (u : ℤ × ℤ) :
    u ∈ hexagonFinset (agentMaxBounds w φ p) ↔
      u ∈ triangleGrid (φ : ℤ) ∧
      (w.1 - p.1) * (u.1 : ℝ) + (w.2 - p.2) * (u.2 : ℝ) = (φ : ℝ) * agentMaxGain w p := by
  have hm0 : 0 ≤ agentMaxGain w p := zero_le_agentMaxGain w p
  have hm1 : w.1 - p.1 ≤ agentMaxGain w p := sub_fst_le_agentMaxGain w p
  have hm2 : w.2 - p.2 ≤ agentMaxGain w p := sub_snd_le_agentMaxGain w p
  have hmax : agentMaxGain w p = 0 ∨ agentMaxGain w p = w.1 - p.1 ∨
      agentMaxGain w p = w.2 - p.2 := by
    rw [agentMaxGain_def]
    rcases max_choice 0 (max (w.1 - p.1) (w.2 - p.2)) with h | h
    · left; exact h
    · rcases max_choice (w.1 - p.1) (w.2 - p.2) with h' | h'
      · right; left; exact h.trans h'
      · right; right; exact h.trans h'
  rw [mem_hexagonFinset_iff, mem_triangleGrid_iff]
  dsimp only [agentMaxBounds]
  split_ifs with h0 h1 h2 h1' h2' h2'' <;> dsimp only
  · refine ⟨fun h ↦ ⟨by omega, ?_⟩, fun ⟨h, heq⟩ ↦ ?_⟩
    · have hsum : (u.1 : ℝ) + (u.2 : ℝ) = (φ : ℝ) := by
        exact_mod_cast (by omega : u.1 + u.2 = (φ : ℤ))
      rw [h1, h2]; nlinarith
    · have h1R : (0 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast h.1
      have h2R : (0 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast h.2.1
      rw [h1, h2] at heq
      have hsumR : (u.1 : ℝ) + (u.2 : ℝ) = (φ : ℝ) := by nlinarith
      have hsumZ : u.1 + u.2 = (φ : ℤ) := by exact_mod_cast hsumR
      omega
  · refine ⟨fun h ↦ ⟨by omega, ?_⟩, fun ⟨h, heq⟩ ↦ ?_⟩
    · have hu1 : (u.1 : ℝ) = (φ : ℝ) := by exact_mod_cast (by omega : u.1 = (φ : ℤ))
      have hu2 : (u.2 : ℝ) = 0 := by exact_mod_cast (by omega : u.2 = 0)
      nlinarith
    · have h1R : (0 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast h.1
      have h2R : (0 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast h.2.1
      have h0R : (u.1 : ℝ) + (u.2 : ℝ) ≤ (φ : ℝ) := by exact_mod_cast h.2.2
      have h2lt : w.2 - p.2 < agentMaxGain w p := lt_of_le_of_ne hm2 h2
      have hu2R : (u.2 : ℝ) = 0 := by nlinarith
      have hu1R : (u.1 : ℝ) = (φ : ℝ) := by nlinarith
      have hu1Z : u.1 = (φ : ℤ) := by exact_mod_cast hu1R
      have hu2Z : u.2 = 0 := by exact_mod_cast hu2R
      omega
  · have h2eq : w.2 - p.2 = agentMaxGain w p := by
      rcases hmax with h | h | h
      · linarith
      · exact absurd h.symm h1
      · exact h.symm
    refine ⟨fun h ↦ ⟨by omega, ?_⟩, fun ⟨h, heq⟩ ↦ ?_⟩
    · have hu1 : (u.1 : ℝ) = 0 := by exact_mod_cast (by omega : u.1 = 0)
      have hu2 : (u.2 : ℝ) = (φ : ℝ) := by exact_mod_cast (by omega : u.2 = (φ : ℤ))
      nlinarith
    · have h1R : (0 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast h.1
      have h2R : (0 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast h.2.1
      have h0R : (u.1 : ℝ) + (u.2 : ℝ) ≤ (φ : ℝ) := by exact_mod_cast h.2.2
      have h1lt : w.1 - p.1 < agentMaxGain w p := lt_of_le_of_ne hm1 h1
      have hu1R : (u.1 : ℝ) = 0 := by nlinarith
      have hu2R : (u.2 : ℝ) = (φ : ℝ) := by nlinarith
      have hu1Z : u.1 = 0 := by exact_mod_cast hu1R
      have hu2Z : u.2 = (φ : ℤ) := by exact_mod_cast hu2R
      omega
  · have hm_eq : agentMaxGain w p = 0 := le_antisymm (not_lt.mp h0) hm0
    refine ⟨fun h ↦ ⟨by omega, ?_⟩, fun ⟨h, _⟩ ↦ by omega⟩
    rw [h1', h2', hm_eq]; ring
  · have hm_eq : agentMaxGain w p = 0 := le_antisymm (not_lt.mp h0) hm0
    have h2lt : w.2 - p.2 < 0 := lt_of_le_of_ne (hm_eq ▸ hm2) h2'
    refine ⟨fun h ↦ ⟨by omega, ?_⟩, fun ⟨h, heq⟩ ↦ ?_⟩
    · have hu2 : (u.2 : ℝ) = 0 := by exact_mod_cast (by omega : u.2 = 0)
      rw [h1', hu2, hm_eq]; ring
    · have h2R : (0 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast h.2.1
      rw [h1', hm_eq] at heq
      have hu2R : (u.2 : ℝ) = 0 := by nlinarith
      have hu2Z : u.2 = 0 := by exact_mod_cast hu2R
      omega
  · have hm_eq : agentMaxGain w p = 0 := le_antisymm (not_lt.mp h0) hm0
    have h1lt : w.1 - p.1 < 0 := lt_of_le_of_ne (hm_eq ▸ hm1) h1'
    refine ⟨fun h ↦ ⟨by omega, ?_⟩, fun ⟨h, heq⟩ ↦ ?_⟩
    · have hu1 : (u.1 : ℝ) = 0 := by exact_mod_cast (by omega : u.1 = 0)
      rw [hu1, h2'', hm_eq]; ring
    · have h1R : (0 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast h.1
      rw [h2'', hm_eq] at heq
      have hu1R : (u.1 : ℝ) = 0 := by nlinarith
      have hu1Z : u.1 = 0 := by exact_mod_cast hu1R
      omega
  · have hm_eq : agentMaxGain w p = 0 := le_antisymm (not_lt.mp h0) hm0
    have h1lt : w.1 - p.1 < 0 := lt_of_le_of_ne (hm_eq ▸ hm1) h1'
    have h2lt : w.2 - p.2 < 0 := lt_of_le_of_ne (hm_eq ▸ hm2) h2''
    refine ⟨fun h ↦ ⟨by omega, ?_⟩, fun ⟨h, heq⟩ ↦ ?_⟩
    · have hu1 : (u.1 : ℝ) = 0 := by exact_mod_cast (by omega : u.1 = 0)
      have hu2 : (u.2 : ℝ) = 0 := by exact_mod_cast (by omega : u.2 = 0)
      rw [hu1, hu2, hm_eq]; ring
    · have h1R : (0 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast h.1
      have h2R : (0 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast h.2.1
      rw [hm_eq] at heq
      have hu1R : (u.1 : ℝ) = 0 := by nlinarith
      have hu2R : (u.2 : ℝ) = 0 := by nlinarith
      have hu1Z : u.1 = 0 := by exact_mod_cast hu1R
      have hu2Z : u.2 = 0 := by exact_mod_cast hu2R
      omega

/-- Global upper bound on tilted valuation $f(x) - \langle p, x \rangle$ for any representation
$R = (G, w, \varphi)$. -/
theorem AssignmentRep.tiltedVal_le_sum_agentMaxGain (R : AssignmentRep) (p : ℝ × ℝ) {x : ℤ × ℤ}
    (hx : x ∈ triangleGrid (R.totalSupply : ℤ)) :
    tiltedVal R.valuation p x ≤
      ∑ i : Fin R.numAgents, (R.supply i : ℝ) * agentMaxGain (R.weights i) p := by
  obtain ⟨y, hy, hyval⟩ := R.exists_optimal_alloc hx
  rw [tiltedVal_def, ← hyval, allocWeight_def, slopePair_def, ← hy.1, ← hy.2.1]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hui : (((y i).1 : ℤ), ((y i).2 : ℤ)) ∈ triangleGrid (R.supply i : ℤ) := by
    rw [mem_triangleGrid_iff]
    have := hy.2.2 i
    omega
  have hle := agent_tilted_le (R.weights i) p (R.supply i) hui
  dsimp only at hle
  push_cast at hle
  linarith

/-- Exact Minkowski-sum characterization of the maximizer set $D_f(p)$ of an assignment
valuation $f$ represented by $R = (G, w, \varphi)$. -/
theorem AssignmentRep.maximizerFinset_eq_sumBounds (R : AssignmentRep) (p : ℝ × ℝ) :
    maximizerFinset (R.totalSupply : ℤ) R.valuation p =
      hexagonFinset (sumBounds Finset.univ fun i : Fin R.numAgents ↦
        agentMaxBounds (R.weights i) (R.supply i) p) := by
  let b : Fin R.numAgents → HexagonBounds :=
    fun i ↦ agentMaxBounds (R.weights i) (R.supply i) p
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin R.numAgents)), IsTightHexagonBounds (b i) :=
    fun i _ ↦ isTightHexagonBounds_agentMaxBounds (R.weights i) (R.supply i) p
  let M : ℝ := ∑ i : Fin R.numAgents, (R.supply i : ℝ) * agentMaxGain (R.weights i) p
  have hattain : ∀ x ∈ hexagonFinset (sumBounds Finset.univ b),
      x ∈ triangleGrid (R.totalSupply : ℤ) ∧ tiltedVal R.valuation p x = M := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := (mem_hexagonFinset_sumBounds_iff Finset.univ b hb x).mp hx
    have hu' : ∀ i : Fin R.numAgents,
        u i ∈ triangleGrid (R.supply i : ℤ) ∧
        ((R.weights i).1 - p.1) * ((u i).1 : ℝ) + ((R.weights i).2 - p.2) * ((u i).2 : ℝ) =
          (R.supply i : ℝ) * agentMaxGain (R.weights i) p :=
      fun i ↦ (mem_hexagonFinset_agentMaxBounds_iff (R.weights i) p (R.supply i) (u i)).mp
        (hu i (Finset.mem_univ i))
    let y : Fin R.numAgents → ℕ × ℕ := fun i ↦ ((u i).1.toNat, (u i).2.toNat)
    have hy_feas : R.IsFeasibleAlloc x y := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 : (∑ i : Fin R.numAgents, ((y i).1 : ℤ)) = ∑ i : Fin R.numAgents, (u i).1 :=
          Finset.sum_congr rfl fun i _ ↦
            Int.toNat_of_nonneg (mem_triangleGrid_iff.mp (hu' i).1).1
        exact h1.trans (congrArg Prod.fst hux)
      · have h2 : (∑ i : Fin R.numAgents, ((y i).2 : ℤ)) = ∑ i : Fin R.numAgents, (u i).2 :=
          Finset.sum_congr rfl fun i _ ↦
            Int.toNat_of_nonneg (mem_triangleGrid_iff.mp (hu' i).1).2.1
        exact h2.trans (congrArg Prod.snd hux)
      · intro i
        have hi := mem_triangleGrid_iff.mp (hu' i).1
        dsimp only [y]; omega
    have hx_grid : x ∈ triangleGrid (R.totalSupply : ℤ) :=
      (R.feasibleAllocsFinset_nonempty_iff x).mp
        ⟨y, (R.mem_feasibleAllocsFinset_iff x y).mpr hy_feas⟩
    have hge : M ≤ tiltedVal R.valuation p x := by
      have hval := R.allocWeight_le_valuation hy_feas
      have hM : R.allocWeight y - slopePair p x = M := by
        rw [allocWeight_def, slopePair_def, ← hy_feas.1, ← hy_feas.2.1]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcast1 : ((y i).1 : ℝ) = ((u i).1 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (mem_triangleGrid_iff.mp (hu' i).1).1
        have hcast2 : ((y i).2 : ℝ) = ((u i).2 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (mem_triangleGrid_iff.mp (hu' i).1).2.1
        rw [hcast1, hcast2]
        linarith [(hu' i).2]
      rw [tiltedVal_def]
      linarith
    exact ⟨hx_grid, le_antisymm (R.tiltedVal_le_sum_agentMaxGain p hx_grid) hge⟩
  have hsum_tight := isTightHexagonBounds_sumBounds Finset.univ b hb
  obtain ⟨x0, hx0⟩ := (tightBounds_hexagonFinset hsum_tight).1
  obtain ⟨hx0_grid, hx0_eq⟩ := hattain x0 hx0
  ext x
  rw [mem_maximizerFinset_iff]
  constructor
  · rintro ⟨hx_grid, hmax⟩
    have hx_ge : M ≤ tiltedVal R.valuation p x := hx0_eq ▸ hmax x0 hx0_grid
    have hx_eq : tiltedVal R.valuation p x = M :=
      le_antisymm (R.tiltedVal_le_sum_agentMaxGain p hx_grid) hx_ge
    obtain ⟨y, hy, hyval⟩ := R.exists_optimal_alloc hx_grid
    have hterm_le : ∀ i : Fin R.numAgents,
        ((R.weights i).1 - p.1) * ((y i).1 : ℝ) + ((R.weights i).2 - p.2) * ((y i).2 : ℝ) ≤
          (R.supply i : ℝ) * agentMaxGain (R.weights i) p := fun i ↦ by
      have hui : (((y i).1 : ℤ), ((y i).2 : ℤ)) ∈ triangleGrid (R.supply i : ℤ) := by
        rw [mem_triangleGrid_iff]; have := hy.2.2 i; omega
      simpa using agent_tilted_le (R.weights i) p (R.supply i) hui
    have hsum_eq : (∑ i : Fin R.numAgents,
        (((R.weights i).1 - p.1) * ((y i).1 : ℝ) + ((R.weights i).2 - p.2) * ((y i).2 : ℝ))) =
        M := by
      rw [← hx_eq, tiltedVal_def, ← hyval, allocWeight_def, slopePair_def, ← hy.1, ← hy.2.1]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hterm_eq : ∀ i : Fin R.numAgents,
        ((R.weights i).1 - p.1) * ((y i).1 : ℝ) + ((R.weights i).2 - p.2) * ((y i).2 : ℝ) =
          (R.supply i : ℝ) * agentMaxGain (R.weights i) p := by
      have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hterm_le i)).mp hsum_eq
      exact fun i ↦ hall i (Finset.mem_univ i)
    refine (mem_hexagonFinset_sumBounds_iff Finset.univ b hb x).mpr
      ⟨fun i ↦ (((y i).1 : ℤ), ((y i).2 : ℤ)), fun i _ ↦ ?_, Prod.ext hy.1 hy.2.1⟩
    rw [mem_hexagonFinset_agentMaxBounds_iff]
    refine ⟨by rw [mem_triangleGrid_iff]; dsimp only; have := hy.2.2 i; omega, ?_⟩
    simpa using hterm_eq i
  · intro hx
    obtain ⟨hx_grid, hx_eq⟩ := hattain x hx
    exact ⟨hx_grid, fun y hy ↦ hx_eq ▸ R.tiltedVal_le_sum_agentMaxGain p hy⟩

/-- Exact maximum tilted value (Legendre–Fenchel conjugate) of an assignment valuation. -/
theorem AssignmentRep.max_tiltedVal_eq_sum_agentMaxGain (R : AssignmentRep) (p : ℝ × ℝ)
    {x : ℤ × ℤ} (hx : x ∈ maximizerFinset (R.totalSupply : ℤ) R.valuation p) :
    tiltedVal R.valuation p x =
      ∑ i : Fin R.numAgents, (R.supply i : ℝ) * agentMaxGain (R.weights i) p := by
  let b : Fin R.numAgents → HexagonBounds :=
    fun i ↦ agentMaxBounds (R.weights i) (R.supply i) p
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin R.numAgents)), IsTightHexagonBounds (b i) :=
    fun i _ ↦ isTightHexagonBounds_agentMaxBounds (R.weights i) (R.supply i) p
  rw [R.maximizerFinset_eq_sumBounds p] at hx
  obtain ⟨u, hu, hux⟩ := (mem_hexagonFinset_sumBounds_iff Finset.univ b hb x).mp hx
  have hu' : ∀ i : Fin R.numAgents,
      u i ∈ triangleGrid (R.supply i : ℤ) ∧
      ((R.weights i).1 - p.1) * ((u i).1 : ℝ) + ((R.weights i).2 - p.2) * ((u i).2 : ℝ) =
        (R.supply i : ℝ) * agentMaxGain (R.weights i) p :=
    fun i ↦ (mem_hexagonFinset_agentMaxBounds_iff (R.weights i) p (R.supply i) (u i)).mp
      (hu i (Finset.mem_univ i))
  let y : Fin R.numAgents → ℕ × ℕ := fun i ↦ ((u i).1.toNat, (u i).2.toNat)
  have hy_feas : R.IsFeasibleAlloc x y := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (∑ i : Fin R.numAgents, ((y i).1 : ℤ)) = ∑ i : Fin R.numAgents, (u i).1 :=
        Finset.sum_congr rfl fun i _ ↦
          Int.toNat_of_nonneg (mem_triangleGrid_iff.mp (hu' i).1).1
      exact h1.trans (congrArg Prod.fst hux)
    · have h2 : (∑ i : Fin R.numAgents, ((y i).2 : ℤ)) = ∑ i : Fin R.numAgents, (u i).2 :=
        Finset.sum_congr rfl fun i _ ↦
          Int.toNat_of_nonneg (mem_triangleGrid_iff.mp (hu' i).1).2.1
      exact h2.trans (congrArg Prod.snd hux)
    · intro i; have hi := mem_triangleGrid_iff.mp (hu' i).1; dsimp only [y]; omega
  have hx_grid : x ∈ triangleGrid (R.totalSupply : ℤ) :=
    (R.feasibleAllocsFinset_nonempty_iff x).mp
      ⟨y, (R.mem_feasibleAllocsFinset_iff x y).mpr hy_feas⟩
  refine le_antisymm (R.tiltedVal_le_sum_agentMaxGain p hx_grid) ?_
  have hval := R.allocWeight_le_valuation hy_feas
  have hM : R.allocWeight y - slopePair p x =
      ∑ i : Fin R.numAgents, (R.supply i : ℝ) * agentMaxGain (R.weights i) p := by
    rw [allocWeight_def, slopePair_def, ← hy_feas.1, ← hy_feas.2.1]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcast1 : ((y i).1 : ℝ) = ((u i).1 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (mem_triangleGrid_iff.mp (hu' i).1).1
    have hcast2 : ((y i).2 : ℝ) = ((u i).2 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (mem_triangleGrid_iff.mp (hu' i).1).2.1
    rw [hcast1, hcast2]
    linarith [(hu' i).2]
  rw [tiltedVal_def]
  linarith

/-- Exact type index of every maximizer set $D_f(p)$ of an assignment valuation:
$\mathrm{setTypeIndex}(D_f(p)) = \sum_{i \in V : w(i) = p} \varphi(i)$. -/
theorem AssignmentRep.setTypeIndex_maximizerFinset (R : AssignmentRep) (p : ℝ × ℝ) :
    setTypeIndex (maximizerFinset (R.totalSupply : ℤ) R.valuation p) =
      ∑ i : Fin R.numAgents, if p = R.weights i then (R.supply i : ℤ) else 0 := by
  let b : Fin R.numAgents → HexagonBounds :=
    fun i ↦ agentMaxBounds (R.weights i) (R.supply i) p
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin R.numAgents)), IsTightHexagonBounds (b i) :=
    fun i _ ↦ isTightHexagonBounds_agentMaxBounds (R.weights i) (R.supply i) p
  rw [R.maximizerFinset_eq_sumBounds p,
    setTypeIndex_hexagonFinset (isTightHexagonBounds_sumBounds Finset.univ b hb),
    typeIndex_sumBounds]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact typeIndex_agentMaxBounds (R.weights i) (R.supply i) p

/-- For every agent $i \in V$, the maximizer set $D_f(w(i))$ is two-dimensional. -/
theorem AssignmentRep.isTwoDimensional_maximizerFinset_of_weight (R : AssignmentRep)
    (i : Fin R.numAgents) :
    IsTwoDimensional (maximizerFinset (R.totalSupply : ℤ) R.valuation (R.weights i)) := by
  let b : Fin R.numAgents → HexagonBounds :=
    fun j ↦ agentMaxBounds (R.weights j) (R.supply j) (R.weights i)
  have hb : ∀ j ∈ (Finset.univ : Finset (Fin R.numAgents)), IsTightHexagonBounds (b j) :=
    fun j _ ↦ isTightHexagonBounds_agentMaxBounds (R.weights j) (R.supply j) (R.weights i)
  rw [R.maximizerFinset_eq_sumBounds (R.weights i)]
  exact isTwoDimensional_sumBounds_of_mem Finset.univ b hb (Finset.mem_univ i)
    (isTwoDimensional_agentMaxBounds_of_eq (R.weights i) (R.supply_pos i))

end Papers.arxiv_2406_06152

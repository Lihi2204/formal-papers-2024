module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathyanarayanan Rengaswami, Theodora
   Bourni, Vasileios Maroulas, "On the Relation between Graph Ricci Curvature and Community
   Structure", arXiv:2407.06197 (v1), https://arxiv.org/abs/2407.06197. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06197.ZeroCurvature

/-!
# Section 4: Three-Community Partition, Table 2 Potential, and Wasserstein/Edge Estimates

This module formalizes Section 4 of Bourni–Maroulas–Rengaswami (`arXiv:2407.06197v1`):
- The 15-subset partition $C_1 = \{x\} \sqcup A \sqcup B \sqcup C \sqcup J$,
  $C_2 = \{y\} \sqcup D \sqcup E \sqcup F \sqcup K$, and
  $C_3 = V \setminus (C_1 \cup C_2) = G \sqcup H \sqcup I \sqcup L \sqcup M$ (Section 4, p. 8).
- The Table 2 Kantorovich potential `threeCommPotential` and its `1`-Lipschitz property
  (`lipschitz_threeCommPotential`, Table 2, p. 8).
- Constraint Equations (6) (`card_C1_decomp`, `card_C2_decomp`, `degree_x_eq`, `degree_y_eq`),
  Wasserstein Estimate (7) (`graphWasserstein_threeComm_ge`), and Intercommunity Edge-Count Bounds
  (8)–(11) (`card_intercommunityEdgesBetween_ge`, `card_intercommunityEdgesOutside_ge`,
  `card_incidentIntercommunityEdges_ge`, `degree_x_le_card_add_A`, `degree_y_le_card_add_F`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_06197

open scoped BigOperators
open MeasureTheory SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. The 15-Subset Partition of $V = C_1 \sqcup C_2 \sqcup C_3$ -/

/-- The complement $C_3 = V \setminus (C_1 \cup C_2)$ of the two distinguished communities. -/
def setC3 (C₁ C₂ : Finset V) : Finset V := Finset.univ \ (C₁ ∪ C₂)

/-- $B = \{z \in C_1 \setminus \{x\} : yz \in \mathcal{E}\}$ (Section 4, p. 8). -/
def setB (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ : Finset V) (x y : V) : Finset V :=
  (C₁.erase x).filter fun z ↦ G.Adj y z

/-- $D = \{w \in C_2 \setminus \{y\} : xw \in \mathcal{E}\}$ (Section 4, p. 8). -/
def setD (G : SimpleGraph V) [DecidableRel G.Adj] (C₂ : Finset V) (x y : V) : Finset V :=
  (C₂.erase y).filter fun w ↦ G.Adj x w

/-- $C = \{z \in C_1 \setminus (\{x\} \cup B) : \exists w \in C_2,\, zw \in \mathcal{E}\}$. -/
def setC (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  ((C₁.erase x) \ setB G C₁ x y).filter fun z ↦ ∃ w ∈ C₂, G.Adj z w

/-- $E = \{w \in C_2 \setminus (\{y\} \cup D) : \exists z \in C_1,\, zw \in \mathcal{E}\}$. -/
def setE (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  ((C₂.erase y) \ setD G C₂ x y).filter fun w ↦ ∃ z ∈ C₁, G.Adj z w

/-- $J = \{z \in C_1 \setminus (\{x\} \cup B \cup C) : \exists v \in C_3,\, zv \in E\}$. -/
def setJ (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  (((C₁.erase x) \ setB G C₁ x y) \ setC G C₁ C₂ x y).filter
    fun z ↦ ∃ v ∈ setC3 C₁ C₂, G.Adj z v

/-- $K = \{w \in C_2 \setminus (\{y\} \cup D \cup E) : \exists v \in C_3,\, wv \in E\}$. -/
def setK (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  (((C₂.erase y) \ setD G C₂ x y) \ setE G C₁ C₂ x y).filter
    fun w ↦ ∃ v ∈ setC3 C₁ C₂, G.Adj w v

/-- $A = C_1 \setminus (\{x\} \cup B \cup C \cup J)$ (Section 4, p. 8). -/
def setA (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  (((C₁.erase x) \ setB G C₁ x y) \ setC G C₁ C₂ x y) \ setJ G C₁ C₂ x y

/-- $F = C_2 \setminus (\{y\} \cup D \cup E \cup K)$ (Section 4, p. 8). -/
def setF (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  (((C₂.erase y) \ setD G C₂ x y) \ setE G C₁ C₂ x y) \ setK G C₁ C₂ x y

/-- $G_{\mathrm{set}} = \{v \in C_3 : xv \in \mathcal{E} \land yv \in \mathcal{E}\}$. -/
def setG (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  (setC3 C₁ C₂).filter fun v ↦ G.Adj x v ∧ G.Adj y v

/-- $H = \{v \in C_3 \setminus G : xv \in \mathcal{E}\}$ (Section 4, p. 8). -/
def setH (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  ((setC3 C₁ C₂) \ setG G C₁ C₂ x y).filter fun v ↦ G.Adj x v

/-- $I = \{v \in C_3 \setminus G : yv \in \mathcal{E}\}$ (Section 4, p. 8). -/
def setI (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  ((setC3 C₁ C₂) \ setG G C₁ C₂ x y).filter fun v ↦ G.Adj y v

/-- $L = \{v \in C_3 \setminus (G \cup H \cup I) :
\exists u \in C_1 \cup C_2,\, uv \in \mathcal{E}\}$ (Section 4, p. 8). -/
def setL (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  (((setC3 C₁ C₂) \ setG G C₁ C₂ x y) \ (setH G C₁ C₂ x y ∪ setI G C₁ C₂ x y)).filter fun v ↦
    ∃ u ∈ C₁ ∪ C₂, G.Adj u v

/-- $M = C_3 \setminus (G \cup H \cup I \cup L)$ (Section 4, p. 8). -/
def setM (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (x y : V) : Finset V :=
  (((setC3 C₁ C₂) \ setG G C₁ C₂ x y) \ (setH G C₁ C₂ x y ∪ setI G C₁ C₂ x y)) \ setL G C₁ C₂ x y

@[simp] theorem mem_setC3 {C₁ C₂ : Finset V} {v : V} :
    v ∈ setC3 C₁ C₂ ↔ v ∉ C₁ ∧ v ∉ C₂ := by simp [setC3, not_or]

/-! ### 2. Table 2 Kantorovich Potential and 1-Lipschitz Property -/

/-- **Table 2 Kantorovich potential** (`tab:dashes`, Section 4, p. 8; Figure 3):
$f(z) = 0$ on $A \cup J \cup M$, $-1$ on $\{x\} \cup B \cup C \cup G \cup H \cup I \cup L$,
$-2$ on $\{y\} \cup D \cup E \cup K$, and $-3$ on $F$. -/
def threeCommPotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (x y : V) (z : V) : ℝ :=
  if z ∈ C₁ then if z ∈ setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y then 0 else -1
  else if z ∈ C₂ then if z ∈ setF G C₁ C₂ x y then -3 else -2
  else if z ∈ setM G C₁ C₂ x y then 0 else -1

/-- Every vertex $z \in C_1$ belongs either to $A \cup J$ or to $\{x\} \cup B \cup C$. -/
theorem mem_setA_union_setJ_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (x y : V) {z : V} (hz : z ∈ C₁) :
    z ∈ setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y ↔
      z ≠ x ∧ z ∉ setB G C₁ x y ∧ z ∉ setC G C₁ C₂ x y := by
  simp only [setA, setJ, Finset.sdiff_union_self_eq_union, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_erase, Finset.mem_filter]; tauto

/-- If $z \in A \cup J$, then $z$ has no neighbor in $C_2$. -/
theorem not_adj_of_mem_setA_union_setJ (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (x y : V) {z w : V}
    (hz : z ∈ setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y) (hw : w ∈ C₂) : ¬G.Adj z w := by
  have hzC1 : z ∈ C₁ := by
    rcases Finset.mem_union.1 hz with h | h <;>
    { simp only [setA, setJ, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase] at h; tauto }
  rcases (mem_setA_union_setJ_iff G C₁ C₂ x y hzC1).1 hz with ⟨hzx, hzB, hzC⟩
  intro hadj; apply hzC; simp only [setC, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨⟨⟨hzx, hzC1⟩, hzB⟩, w, hw, hadj⟩

/-- If $w \in F$, then $w$ has no neighbor in $C_1 \cup C_3$. -/
theorem not_adj_of_mem_setF (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (x y : V) {w u : V}
    (hw : w ∈ setF G C₁ C₂ x y) (hu : u ∉ C₂) : ¬G.Adj w u := by
  simp only [setF, setK, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase] at hw
  rcases hw with ⟨⟨⟨⟨hwy, hwC2⟩, hwD⟩, hwE⟩, hwK⟩; intro hadj
  by_cases huC1 : u ∈ C₁
  · apply hwE; simp only [setE, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨⟨⟨hwy, hwC2⟩, hwD⟩, u, huC1, hadj.symm⟩
  · exact hwK ⟨⟨⟨⟨hwy, hwC2⟩, hwD⟩, hwE⟩, u, mem_setC3.2 ⟨huC1, hu⟩, hadj⟩

/-- If $v \in M$, then $v$ has no neighbor in $C_1 \cup C_2$. -/
theorem not_adj_of_mem_setM (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (x y : V) {v u : V}
    (hv : v ∈ setM G C₁ C₂ x y) (hu : u ∈ C₁ ∪ C₂) : ¬G.Adj u v := by
  simp only [setM, setL, Finset.mem_sdiff, Finset.mem_filter] at hv
  exact fun hadj ↦ hv.2 ⟨hv.1, u, hu, hadj⟩

/-- **Table 2 potential is 1-Lipschitz** (`lipschitz_threeCommPotential`, Section 4, p. 8):
For any two adjacent vertices $u, v$ in $G$, $|f(u) - f(v)| \le 1$. -/
theorem lipschitz_threeCommPotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (hdisj : Disjoint C₁ C₂) (x y : V) :
    ∀ u v : V, G.Adj u v →
      |threeCommPotential G C₁ C₂ x y u - threeCommPotential G C₁ C₂ x y v| ≤ 1 := by
  intro u v huv
  have hnotC2 : ∀ z ∈ C₁, z ∉ C₂ := fun z hz ↦ Finset.disjoint_left.1 hdisj hz
  by_cases hu1 : u ∈ C₁
  · by_cases hv1 : v ∈ C₁
    · simp only [threeCommPotential, hu1, hv1, ↓reduceIte]; split_ifs <;> norm_num
    · by_cases hv2 : v ∈ C₂
      · have huAJ : u ∉ setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y :=
          fun h ↦ not_adj_of_mem_setA_union_setJ G C₁ C₂ x y h hv2 huv
        have hvF : v ∉ setF G C₁ C₂ x y :=
          fun h ↦ not_adj_of_mem_setF G C₁ C₂ x y h (hnotC2 u hu1) huv.symm
        simp only [threeCommPotential, hu1, hv1, hv2, huAJ, hvF, ↓reduceIte]; norm_num
      · simp only [threeCommPotential, hu1, hv1, hv2, ↓reduceIte]; split_ifs <;> norm_num
  · by_cases hu2 : u ∈ C₂
    · by_cases hv1 : v ∈ C₁
      · have hvAJ : v ∉ setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y :=
          fun h ↦ not_adj_of_mem_setA_union_setJ G C₁ C₂ x y h hu2 huv.symm
        have huF : u ∉ setF G C₁ C₂ x y :=
          fun h ↦ not_adj_of_mem_setF G C₁ C₂ x y h (hnotC2 v hv1) huv
        simp only [threeCommPotential, hu1, hu2, hv1, hvAJ, huF, ↓reduceIte]; norm_num
      · by_cases hv2 : v ∈ C₂
        · simp only [threeCommPotential, hu1, hu2, hv1, hv2, ↓reduceIte]; split_ifs <;> norm_num
        · have huF : u ∉ setF G C₁ C₂ x y := fun h ↦ not_adj_of_mem_setF G C₁ C₂ x y h hv2 huv
          have hvM : v ∉ setM G C₁ C₂ x y :=
            fun h ↦ not_adj_of_mem_setM G C₁ C₂ x y h (Finset.mem_union_right _ hu2) huv
          simp only [threeCommPotential, hu1, hu2, hv1, hv2, huF, hvM, ↓reduceIte]; norm_num
    · by_cases hv1 : v ∈ C₁
      · simp only [threeCommPotential, hu1, hu2, hv1, ↓reduceIte]; split_ifs <;> norm_num
      · by_cases hv2 : v ∈ C₂
        · have hvF : v ∉ setF G C₁ C₂ x y := fun h ↦ not_adj_of_mem_setF G C₁ C₂ x y h hu2 huv.symm
          have huM : u ∉ setM G C₁ C₂ x y :=
            fun h ↦ not_adj_of_mem_setM G C₁ C₂ x y h (Finset.mem_union_right _ hv2) huv.symm
          simp only [threeCommPotential, hu1, hu2, hv1, hv2, hvF, huM, ↓reduceIte]; norm_num
        · simp only [threeCommPotential, hu1, hu2, hv1, hv2, ↓reduceIte]; split_ifs <;> norm_num

/-! ### 3. Constraint Equations (6) (`eqn:constraint_3comm`) -/

/-- **Constraint Equation (6a) (`card_C1_decomp`, Section 4, p. 8)**:
$|A| + |B| + |C| + |J| + 1 = |C_1|$. -/
theorem card_C1_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) {x : V} (hx : x ∈ C₁) (y : V) :
    (setA G C₁ C₂ x y).card + (setB G C₁ x y).card + (setC G C₁ C₂ x y).card +
      (setJ G C₁ C₂ x y).card + 1 = C₁.card := by
  have h1 : (setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card =
      (((C₁.erase x) \ setB G C₁ x y) \ setC G C₁ C₂ x y).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have h2 : (((C₁.erase x) \ setB G C₁ x y) \ setC G C₁ C₂ x y).card +
      (setC G C₁ C₂ x y).card = ((C₁.erase x) \ setB G C₁ x y).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have h3 : ((C₁.erase x) \ setB G C₁ x y).card + (setB G C₁ x y).card = (C₁.erase x).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have h4 := Finset.card_erase_add_one hx; omega

/-- **Constraint Equation (6b) (`card_C2_decomp`, Section 4, p. 8)**:
$|D| + |E| + |F| + |K| + 1 = |C_2|$. -/
theorem card_C2_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (x : V) {y : V} (hy : y ∈ C₂) :
    (setD G C₂ x y).card + (setE G C₁ C₂ x y).card + (setF G C₁ C₂ x y).card +
      (setK G C₁ C₂ x y).card + 1 = C₂.card := by
  have h1 : (setF G C₁ C₂ x y).card + (setK G C₁ C₂ x y).card =
      (((C₂.erase y) \ setD G C₂ x y) \ setE G C₁ C₂ x y).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have h2 : (((C₂.erase y) \ setD G C₂ x y) \ setE G C₁ C₂ x y).card +
      (setE G C₁ C₂ x y).card = ((C₂.erase y) \ setD G C₂ x y).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have h3 : ((C₂.erase y) \ setD G C₂ x y).card + (setD G C₂ x y).card = (C₂.erase y).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have h4 := Finset.card_erase_add_one hy; omega

/-- The neighbor set of $x$ decomposes into $(C_1 \setminus \{x\}) \cup (\{y\} \cup D) \cup
(G \cup H)$. -/
theorem neighborFinset_x_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    G.neighborFinset x =
      (C₁.erase x) ∪ (insert y (setD G C₂ x y)) ∪ (setG G C₁ C₂ x y ∪ setH G C₁ C₂ x y) := by
  ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
    Finset.mem_insert, setD, setG, setH, Finset.mem_filter, Finset.mem_sdiff, mem_setC3]
  refine ⟨fun hxz ↦ ?_, ?_⟩
  · by_cases hz1 : z ∈ C₁
    · exact Or.inl (Or.inl ⟨fun h ↦ G.ne_of_adj hxz h.symm, hz1⟩)
    · by_cases hz2 : z ∈ C₂
      · by_cases hzy : z = y
        · exact Or.inl (Or.inr (Or.inl hzy))
        · exact Or.inl (Or.inr (Or.inr ⟨⟨hzy, hz2⟩, hxz⟩))
      · by_cases hyz : G.Adj y z
        · exact Or.inr (Or.inl ⟨⟨hz1, hz2⟩, hxz, hyz⟩)
        · exact Or.inr (Or.inr ⟨⟨⟨hz1, hz2⟩, fun h ↦ hyz h.2.2⟩, hxz⟩)
  · rintro ((⟨hzx, hz1⟩ | (rfl | ⟨_, hxz⟩)) | (⟨_, hxz, _⟩ | ⟨_, hxz⟩))
    · exact hC₁.adj_of_mem hx hz1 (Ne.symm hzx)
    · exact hadj
    · exact hxz
    · exact hxz
    · exact hxz

/-- **Constraint Equation (6c) (`degree_x_eq`, p. 8)**: $|C_1| + |D| + |G| + |H| = d_x$. -/
theorem degree_x_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    C₁.card + (setD G C₂ x y).card + (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card =
      G.degree x := by
  rw [← G.card_neighborFinset_eq_degree, neighborFinset_x_eq G hC₁ hx hy hadj]
  have hsub1 : C₁.erase x ⊆ C₁ := Finset.erase_subset x C₁
  have hsub2 : insert y (setD G C₂ x y) ⊆ C₂ :=
    Finset.insert_subset_iff.2 ⟨hy, (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)⟩
  have hsub3 : setG G C₁ C₂ x y ∪ setH G C₁ C₂ x y ⊆ setC3 C₁ C₂ :=
    Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hd12 : Disjoint (C₁.erase x) (insert y (setD G C₂ x y)) := hdisj.mono hsub1 hsub2
  have hd123 : Disjoint ((C₁.erase x) ∪ (insert y (setD G C₂ x y)))
      (setG G C₁ C₂ x y ∪ setH G C₁ C₂ x y) :=
    Disjoint.mono (Finset.union_subset_union hsub1 hsub2) hsub3 Finset.disjoint_sdiff
  have hdGH : Disjoint (setG G C₁ C₂ x y) (setH G C₁ C₂ x y) :=
    Finset.disjoint_left.2 fun v hvG hvH ↦ ((Finset.mem_filter.1 hvH).1 |> Finset.mem_sdiff.1).2 hvG
  have hyD : y ∉ setD G C₂ x y := fun h ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    Finset.card_union_of_disjoint hdGH, Finset.card_insert_of_notMem hyD]
  have hC1 := Finset.card_erase_add_one hx; omega

/-- The neighbor set of $y$ decomposes into $(\{x\} \cup B) \cup (C_2 \setminus \{y\}) \cup
(G \cup I)$. -/
theorem neighborFinset_y_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₂ : IsCommunity G C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    G.neighborFinset y =
      (insert x (setB G C₁ x y)) ∪ (C₂.erase y) ∪ (setG G C₁ C₂ x y ∪ setI G C₁ C₂ x y) := by
  ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
    Finset.mem_insert, setB, setG, setI, Finset.mem_filter, Finset.mem_sdiff, mem_setC3]
  refine ⟨fun hyz ↦ ?_, ?_⟩
  · by_cases hz1 : z ∈ C₁
    · by_cases hzx : z = x
      · exact Or.inl (Or.inl (Or.inl hzx))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hzx, hz1⟩, hyz⟩))
    · by_cases hz2 : z ∈ C₂
      · exact Or.inl (Or.inr ⟨fun h ↦ G.ne_of_adj hyz h.symm, hz2⟩)
      · by_cases hxz : G.Adj x z
        · exact Or.inr (Or.inl ⟨⟨hz1, hz2⟩, hxz, hyz⟩)
        · exact Or.inr (Or.inr ⟨⟨⟨hz1, hz2⟩, fun h ↦ hxz h.2.1⟩, hyz⟩)
  · rintro (((rfl | ⟨_, hyz⟩) | ⟨hzy, hz2⟩) | (⟨_, _, hyz⟩ | ⟨_, hyz⟩))
    · exact hadj.symm
    · exact hyz
    · exact hC₂.adj_of_mem hy hz2 (Ne.symm hzy)
    · exact hyz
    · exact hyz

/-- **Constraint Equation (6d) (`degree_y_eq`, p. 8)**: $|C_2| + |B| + |G| + |I| = d_y$. -/
theorem degree_y_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₂ : IsCommunity G C₂) (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    C₂.card + (setB G C₁ x y).card + (setG G C₁ C₂ x y).card + (setI G C₁ C₂ x y).card =
      G.degree y := by
  rw [← G.card_neighborFinset_eq_degree, neighborFinset_y_eq G hC₂ hx hy hadj]
  have hsub1 : insert x (setB G C₁ x y) ⊆ C₁ :=
    Finset.insert_subset_iff.2 ⟨hx, (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)⟩
  have hsub2 : C₂.erase y ⊆ C₂ := Finset.erase_subset y C₂
  have hsub3 : setG G C₁ C₂ x y ∪ setI G C₁ C₂ x y ⊆ setC3 C₁ C₂ :=
    Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hd12 : Disjoint (insert x (setB G C₁ x y)) (C₂.erase y) := hdisj.mono hsub1 hsub2
  have hd123 : Disjoint ((insert x (setB G C₁ x y)) ∪ (C₂.erase y))
      (setG G C₁ C₂ x y ∪ setI G C₁ C₂ x y) :=
    Disjoint.mono (Finset.union_subset_union hsub1 hsub2) hsub3 Finset.disjoint_sdiff
  have hdGI : Disjoint (setG G C₁ C₂ x y) (setI G C₁ C₂ x y) :=
    Finset.disjoint_left.2 fun v hvG hvI ↦ ((Finset.mem_filter.1 hvI).1 |> Finset.mem_sdiff.1).2 hvG
  have hxB : x ∉ setB G C₁ x y := fun h ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    Finset.card_union_of_disjoint hdGI, Finset.card_insert_of_notMem hxB]
  have hC2 := Finset.card_erase_add_one hy; omega

/-! ### 4. Wasserstein Estimate (7) (`eqn:wass_estim`) -/

private lemma sum_threeCommPotential_add_one_neighborFinset_x
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    (∑ z ∈ G.neighborFinset x, (threeCommPotential G C₁ C₂ x y z + 1)) =
      ((setA G C₁ C₂ x y).card : ℝ) + (setJ G C₁ C₂ x y).card - 1 - (setD G C₂ x y).card := by
  have hsub1 : C₁.erase x ⊆ C₁ := Finset.erase_subset x C₁
  have hsub2 : insert y (setD G C₂ x y) ⊆ C₂ :=
    Finset.insert_subset_iff.2 ⟨hy, (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)⟩
  have hsub3 : setG G C₁ C₂ x y ∪ setH G C₁ C₂ x y ⊆ setC3 C₁ C₂ :=
    Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hd12 : Disjoint (C₁.erase x) (insert y (setD G C₂ x y)) := hdisj.mono hsub1 hsub2
  have hd123 : Disjoint ((C₁.erase x) ∪ (insert y (setD G C₂ x y)))
      (setG G C₁ C₂ x y ∪ setH G C₁ C₂ x y) :=
    Disjoint.mono (Finset.union_subset_union hsub1 hsub2) hsub3 Finset.disjoint_sdiff
  rw [neighborFinset_x_eq G hC₁ hx hy hadj, Finset.sum_union hd123, Finset.sum_union hd12]
  have hAJ_sub : setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y ⊆ C₁.erase x :=
    Finset.union_subset
      (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
  have hdAJ : Disjoint (setA G C₁ C₂ x y) (setJ G C₁ C₂ x y) := Finset.sdiff_disjoint
  have hsum1 : (∑ z ∈ C₁.erase x, (threeCommPotential G C₁ C₂ x y z + 1)) =
      ((setA G C₁ C₂ x y).card : ℝ) + (setJ G C₁ C₂ x y).card := by
    rw [← Finset.sum_sdiff hAJ_sub]
    have h0 : ∑ z ∈ (C₁.erase x) \ (setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y),
        (threeCommPotential G C₁ C₂ x y z + 1) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rcases Finset.mem_sdiff.1 hz with ⟨hz1, hz2⟩; simp [threeCommPotential, hsub1 hz1, hz2]
    have h1 : ∀ z ∈ setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y,
        threeCommPotential G C₁ C₂ x y z + 1 = 1 := fun z hz ↦ by
      simp [threeCommPotential, hsub1 (hAJ_sub hz), hz]
    rw [h0, zero_add, Finset.sum_congr rfl h1, Finset.sum_const,
      Finset.card_union_of_disjoint hdAJ, nsmul_eq_mul, mul_one, Nat.cast_add]
  have hyD : y ∉ setD G C₂ x y := fun h ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
  have hsum2 : (∑ z ∈ insert y (setD G C₂ x y), (threeCommPotential G C₁ C₂ x y z + 1)) =
      -(1 + ((setD G C₂ x y).card : ℝ)) := by
    have hval : ∀ z ∈ insert y (setD G C₂ x y),
        threeCommPotential G C₁ C₂ x y z + 1 = -1 := fun z hz ↦ by
      have hzC2 : z ∈ C₂ := hsub2 hz
      have hznotF : z ∉ setF G C₁ C₂ x y := by
        rcases Finset.mem_insert.1 hz with rfl | hzD
        · intro h; exact (Finset.mem_erase.1
            (Finset.sdiff_subset (Finset.sdiff_subset (Finset.sdiff_subset h)))).1 rfl
        · intro h; exact (Finset.mem_sdiff.1
            (Finset.sdiff_subset (Finset.sdiff_subset h))).2 hzD
      simp [threeCommPotential, Finset.disjoint_right.1 hdisj hzC2, hzC2, hznotF]; norm_num
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_insert_of_notMem hyD,
      nsmul_eq_mul]; push_cast; ring
  have hsum3 : (∑ z ∈ setG G C₁ C₂ x y ∪ setH G C₁ C₂ x y,
      (threeCommPotential G C₁ C₂ x y z + 1)) = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rcases mem_setC3.1 (hsub3 hz) with ⟨hz1, hz2⟩
      have hznotM : z ∉ setM G C₁ C₂ x y := by
        intro hM; simp only [setM, Finset.mem_sdiff, Finset.mem_union] at hM
        rcases Finset.mem_union.1 hz with hG | hH
        · exact hM.1.1.2 hG
        · exact hM.1.2 (Or.inl hH)
      simp [threeCommPotential, hz1, hz2, hznotM]
  rw [hsum1, hsum2, hsum3]; ring

private lemma sum_threeCommPotential_add_two_neighborFinset_y
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₂ : IsCommunity G C₂) (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    (∑ z ∈ G.neighborFinset y, (threeCommPotential G C₁ C₂ x y z + 2)) =
      1 + ((setB G C₁ x y).card : ℝ) + (setG G C₁ C₂ x y).card +
        (setI G C₁ C₂ x y).card - (setF G C₁ C₂ x y).card := by
  have hsub1 : insert x (setB G C₁ x y) ⊆ C₁ :=
    Finset.insert_subset_iff.2 ⟨hx, (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)⟩
  have hsub2 : C₂.erase y ⊆ C₂ := Finset.erase_subset y C₂
  have hsub3 : setG G C₁ C₂ x y ∪ setI G C₁ C₂ x y ⊆ setC3 C₁ C₂ :=
    Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hd12 : Disjoint (insert x (setB G C₁ x y)) (C₂.erase y) := hdisj.mono hsub1 hsub2
  have hd123 : Disjoint ((insert x (setB G C₁ x y)) ∪ (C₂.erase y))
      (setG G C₁ C₂ x y ∪ setI G C₁ C₂ x y) :=
    Disjoint.mono (Finset.union_subset_union hsub1 hsub2) hsub3 Finset.disjoint_sdiff
  rw [neighborFinset_y_eq G hC₂ hx hy hadj, Finset.sum_union hd123, Finset.sum_union hd12]
  have hxB : x ∉ setB G C₁ x y := fun h ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
  have hsum1 : (∑ z ∈ insert x (setB G C₁ x y), (threeCommPotential G C₁ C₂ x y z + 2)) =
      1 + ((setB G C₁ x y).card : ℝ) := by
    have hval : ∀ z ∈ insert x (setB G C₁ x y),
        threeCommPotential G C₁ C₂ x y z + 2 = 1 := fun z hz ↦ by
      have hzC1 : z ∈ C₁ := hsub1 hz
      have hznotAJ : z ∉ setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y := fun hAJ ↦ by
        rcases (mem_setA_union_setJ_iff G C₁ C₂ x y hzC1).1 hAJ with ⟨hzx, hzB, _⟩
        rcases Finset.mem_insert.1 hz with rfl | hB
        · exact hzx rfl
        · exact hzB hB
      simp [threeCommPotential, hzC1, hznotAJ]; norm_num
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_insert_of_notMem hxB,
      nsmul_eq_mul]; push_cast; ring
  have hF_sub : setF G C₁ C₂ x y ⊆ C₂.erase y :=
    Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hsum2 : (∑ z ∈ C₂.erase y, (threeCommPotential G C₁ C₂ x y z + 2)) =
      -((setF G C₁ C₂ x y).card : ℝ) := by
    rw [← Finset.sum_sdiff hF_sub]
    have h0 : ∑ z ∈ (C₂.erase y) \ setF G C₁ C₂ x y,
        (threeCommPotential G C₁ C₂ x y z + 2) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rcases Finset.mem_sdiff.1 hz with ⟨hz1, hz2⟩
        simp [threeCommPotential, Finset.disjoint_right.1 hdisj (hsub2 hz1), hsub2 hz1, hz2]
    have h1 : ∀ z ∈ setF G C₁ C₂ x y,
        threeCommPotential G C₁ C₂ x y z + 2 = -1 := fun z hz ↦ by
      have hzC2 : z ∈ C₂ := hsub2 (hF_sub hz)
      simp [threeCommPotential, Finset.disjoint_right.1 hdisj hzC2, hzC2, hz]; norm_num
    rw [h0, zero_add, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
  have hdGI : Disjoint (setG G C₁ C₂ x y) (setI G C₁ C₂ x y) :=
    Finset.disjoint_left.2 fun v hvG hvI ↦ ((Finset.mem_filter.1 hvI).1 |> Finset.mem_sdiff.1).2 hvG
  have hsum3 : (∑ z ∈ setG G C₁ C₂ x y ∪ setI G C₁ C₂ x y,
      (threeCommPotential G C₁ C₂ x y z + 2)) =
        ((setG G C₁ C₂ x y).card : ℝ) + (setI G C₁ C₂ x y).card := by
    have hval : ∀ z ∈ setG G C₁ C₂ x y ∪ setI G C₁ C₂ x y,
        threeCommPotential G C₁ C₂ x y z + 2 = 1 := fun z hz ↦ by
      rcases mem_setC3.1 (hsub3 hz) with ⟨hz1, hz2⟩
      have hznotM : z ∉ setM G C₁ C₂ x y := by
        intro hM; simp only [setM, Finset.mem_sdiff, Finset.mem_union] at hM
        rcases Finset.mem_union.1 hz with hG | hI
        · exact hM.1.1.2 hG
        · exact hM.1.2 (Or.inr hI)
      simp [threeCommPotential, hz1, hz2, hznotM]; norm_num
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_union_of_disjoint hdGI,
      nsmul_eq_mul, mul_one, Nat.cast_add]
  rw [hsum1, hsum2, hsum3]; ring

/-- **Equation (7) (`graphWasserstein_threeComm_ge`, `eqn:wass_estim`, Section 4, p. 8–9)**:
For any intercommunity edge $e = xy$ ($x \in C_1, y \in C_2$) and $\alpha \in [0, 1]$,
$$W(m_x^\alpha, m_y^\alpha) \ge \alpha + (1 - \alpha)\left[
  \frac{|C_1| - 1 + |A| + |J| + |G| + |H|}{d_x} +
  \frac{|C_2| - 1 + |F|}{d_y} - 1\right].$$ -/
theorem graphWasserstein_threeComm_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    α + (1 - α) *
      (((C₁.card : ℝ) - 1 + (setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card +
          (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card) / (G.degree x : ℝ) +
       ((C₂.card : ℝ) - 1 + (setF G C₁ C₂ x y).card) / (G.degree y : ℝ) - 1) ≤
      graphWasserstein G (lazyNeighborWeight G α x) (lazyNeighborWeight G α y) := by
  have hdx_ne : (G.degree x : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast G.degree_pos_of_adj hadj)
  have hdy_ne : (G.degree y : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast G.degree_pos_of_adj hadj.symm)
  have hμx := isWeightVec_lazyNeighborWeight G hα₀ hα₁ (G.degree_pos_of_adj hadj)
  have hμy := isWeightVec_lazyNeighborWeight G hα₀ hα₁ (G.degree_pos_of_adj hadj.symm)
  let f := threeCommPotential G C₁ C₂ x y
  refine le_trans ?_ (sum_mul_sub_le_graphWasserstein G hμx hμy
    (fun u v hu hv ↦ reachable_of_lazyNeighborWeight_pos G hadj hu hv)
    (lipschitz_threeCommPotential G C₁ C₂ hdisj x y))
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hfx : f x + 1 = 0 := by
    have hxnotAJ : x ∉ setA G C₁ C₂ x y ∪ setJ G C₁ C₂ x y :=
      fun h ↦ ((mem_setA_union_setJ_iff G C₁ C₂ x y hx).1 h).1 rfl
    simp [f, threeCommPotential, hx, hxnotAJ]
  have hfy : f y + 2 = 0 := by
    have hynotF : y ∉ setF G C₁ C₂ x y := fun h ↦
      (Finset.mem_erase.1 (Finset.sdiff_subset (Finset.sdiff_subset (Finset.sdiff_subset h)))).1 rfl
    simp [f, threeCommPotential, Finset.disjoint_right.1 hdisj hy, hy, hynotF]
  have hsum_x : (∑ z : V, f z * lazyNeighborWeight G α x z) =
      -1 + (1 - α) / (G.degree x : ℝ) *
        (((setA G C₁ C₂ x y).card : ℝ) + (setJ G C₁ C₂ x y).card - 1 - (setD G C₂ x y).card) := by
    have hshift : ∀ z : V, f z * lazyNeighborWeight G α x z =
        -lazyNeighborWeight G α x z + (f z + 1) * lazyNeighborWeight G α x z := fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun z _ ↦ hshift z, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      hμx.sum_eq_one, sum_mul_lazyNeighborWeight, hfx, mul_zero, zero_add,
      sum_threeCommPotential_add_one_neighborFinset_x G hC₁ hdisj hx hy hadj]
  have hsum_y : (∑ z : V, f z * lazyNeighborWeight G α y z) =
      -2 + (1 - α) / (G.degree y : ℝ) *
        (1 + ((setB G C₁ x y).card : ℝ) + (setG G C₁ C₂ x y).card +
          (setI G C₁ C₂ x y).card - (setF G C₁ C₂ x y).card) := by
    have hshift : ∀ z : V, f z * lazyNeighborWeight G α y z =
        (-2 : ℝ) * lazyNeighborWeight G α y z + (f z + 2) * lazyNeighborWeight G α y z :=
      fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun z _ ↦ hshift z, Finset.sum_add_distrib, ← Finset.mul_sum,
      hμy.sum_eq_one, mul_one, sum_mul_lazyNeighborWeight, hfy, mul_zero, zero_add,
      sum_threeCommPotential_add_two_neighborFinset_y G hC₂ hdisj hx hy hadj]
  have hdx_eq : (C₁.card : ℝ) + (setD G C₂ x y).card + (setG G C₁ C₂ x y).card +
      (setH G C₁ C₂ x y).card = (G.degree x : ℝ) := by
    exact_mod_cast degree_x_eq G hC₁ hdisj hx hy hadj
  have hdy_eq : (C₂.card : ℝ) + (setB G C₁ x y).card + (setG G C₁ C₂ x y).card +
      (setI G C₁ C₂ x y).card = (G.degree y : ℝ) := by
    exact_mod_cast degree_y_eq G hC₂ hdisj hx hy hadj
  rw [hsum_x, hsum_y]
  have hfrac_x : (((setA G C₁ C₂ x y).card : ℝ) + (setJ G C₁ C₂ x y).card - 1 -
      (setD G C₂ x y).card) / (G.degree x : ℝ) =
      ((C₁.card : ℝ) - 1 + (setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card +
        (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card) / (G.degree x : ℝ) - 1 := by
    rw [div_sub_one hdx_ne]; congr 1; linarith
  have hfrac_y : (1 + ((setB G C₁ x y).card : ℝ) + (setG G C₁ C₂ x y).card +
      (setI G C₁ C₂ x y).card - (setF G C₁ C₂ x y).card) / (G.degree y : ℝ) =
      1 - ((C₂.card : ℝ) - 1 + (setF G C₁ C₂ x y).card) / (G.degree y : ℝ) := by
    rw [one_sub_div hdy_ne]; congr 1; linarith
  have heq :
      -1 + (1 - α) / (G.degree x : ℝ) *
        (((setA G C₁ C₂ x y).card : ℝ) + (setJ G C₁ C₂ x y).card - 1 - (setD G C₂ x y).card) -
      (-2 + (1 - α) / (G.degree y : ℝ) *
        (1 + ((setB G C₁ x y).card : ℝ) + (setG G C₁ C₂ x y).card +
          (setI G C₁ C₂ x y).card - (setF G C₁ C₂ x y).card)) =
      1 + (1 - α) * ((((setA G C₁ C₂ x y).card : ℝ) + (setJ G C₁ C₂ x y).card - 1 -
          (setD G C₂ x y).card) / (G.degree x : ℝ)) -
        (1 - α) * ((1 + ((setB G C₁ x y).card : ℝ) + (setG G C₁ C₂ x y).card +
          (setI G C₁ C₂ x y).card - (setF G C₁ C₂ x y).card) / (G.degree y : ℝ)) := by ring
  rw [heq, hfrac_x, hfrac_y]; linarith

/-! ### 5. Intercommunity Edge-Count Bounds (8)–(11) -/

private lemma card_le_intercommunityEdgesBetween_of_pairs
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂) (P : Finset (V × V))
    (hP : ∀ p ∈ P, p.1 ∈ C₁ ∧ p.2 ∈ C₂ ∧ G.Adj p.1 p.2) :
    P.card ≤ (intercommunityEdgesBetween G C₁ C₂).card := by
  let emb : (V × V) → Sym2 V := fun p ↦ s(p.1, p.2)
  have hinj : Set.InjOn emb P := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; exact Finset.disjoint_left.1 hdisj (hP p₁ hp₁).1 (h1 ▸ (hP p₂ hp₂).2.1)
  rw [← Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card fun e he ↦ ?_
  rcases Finset.mem_image.1 he with ⟨p, hp, rfl⟩
  rcases hP p hp with ⟨hp1, hp2, hadj⟩
  exact (mem_intercommunityEdgesBetween G C₁ C₂ _).2
    ⟨SimpleGraph.mem_edgeFinset.2 hadj, p.1, hp1, p.2, hp2, rfl⟩

/-- **Equation (8a) (`card_intercommunityEdgesBetween_ge`, Section 4, p. 9)**:
$k_1 \ge 1 + |B| + |D| + \max(|C|, |E|)$. -/
theorem card_intercommunityEdgesBetween_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    1 + (setB G C₁ x y).card + (setD G C₂ x y).card +
      max (setC G C₁ C₂ x y).card (setE G C₁ C₂ x y).card ≤
        (intercommunityEdgesBetween G C₁ C₂).card := by
  classical
  have hB_mem : ∀ z ∈ setB G C₁ x y, z ∈ C₁ ∧ z ≠ x ∧ G.Adj z y := fun z hz ↦ by
    simp only [setB, Finset.mem_filter, Finset.mem_erase] at hz; exact ⟨hz.1.2, hz.1.1, hz.2.symm⟩
  have hD_mem : ∀ w ∈ setD G C₂ x y, w ∈ C₂ ∧ w ≠ y ∧ G.Adj x w := fun w hw ↦ by
    simp only [setD, Finset.mem_filter, Finset.mem_erase] at hw; exact ⟨hw.1.2, hw.1.1, hw.2⟩
  let P₀ : Finset (V × V) := {(x, y)} ∪
    ((setB G C₁ x y).image (fun z ↦ (z, y)) ∪ (setD G C₂ x y).image (fun w ↦ (x, w)))
  have hP₀_card : P₀.card = 1 + (setB G C₁ x y).card + (setD G C₂ x y).card := by
    have hdBD : Disjoint ((setB G C₁ x y).image fun z ↦ (z, y))
        ((setD G C₂ x y).image fun w ↦ (x, w)) := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_image.1 h1 with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨w, hw, heq⟩; exact (hD_mem w hw).2.1 (Prod.mk.inj heq).2
    have hd0 : Disjoint ({(x, y)} : Finset (V × V))
        ((setB G C₁ x y).image (fun z ↦ (z, y)) ∪ (setD G C₂ x y).image (fun w ↦ (x, w))) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union]; rintro (hB | hD)
      · rcases Finset.mem_image.1 hB with ⟨z, hz, heq⟩; exact (hB_mem z hz).2.1 (Prod.mk.inj heq).1
      · rcases Finset.mem_image.1 hD with ⟨w, hw, heq⟩; exact (hD_mem w hw).2.1 (Prod.mk.inj heq).2
    rw [Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hdBD,
      Finset.card_singleton, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]; omega
  have hP₀_valid : ∀ p ∈ P₀, p.1 ∈ C₁ ∧ p.2 ∈ C₂ ∧ G.Adj p.1 p.2 := by
    intro p hp; simp only [P₀, Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with rfl | hB | hD
    · exact ⟨hx, hy, hadj⟩
    · rcases Finset.mem_image.1 hB with ⟨z, hz, rfl⟩; exact ⟨(hB_mem z hz).1, hy, (hB_mem z hz).2.2⟩
    · rcases Finset.mem_image.1 hD with ⟨w, hw, rfl⟩; exact ⟨hx, (hD_mem w hw).1, (hD_mem w hw).2.2⟩
  have hC_bound : 1 + (setB G C₁ x y).card + (setD G C₂ x y).card + (setC G C₁ C₂ x y).card ≤
      (intercommunityEdgesBetween G C₁ C₂).card := by
    let wOf : V → V := fun z ↦ if h : ∃ w ∈ C₂, G.Adj z w then Classical.choose h else y
    have hwOf : ∀ z ∈ setC G C₁ C₂ x y,
        z ∈ C₁ ∧ z ≠ x ∧ z ∉ setB G C₁ x y ∧ wOf z ∈ C₂ ∧ G.Adj z (wOf z) := fun z hz ↦ by
      simp only [setC, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase] at hz
      have hex : ∃ w ∈ C₂, G.Adj z w := hz.2; have hspec := Classical.choose_spec hex
      have hw : wOf z = Classical.choose hex := by simp only [wOf, hex, ↓reduceDIte]
      exact ⟨hz.1.1.2, hz.1.1.1, hz.1.2, hw.symm ▸ hspec.1, hw.symm ▸ hspec.2⟩
    let PC : Finset (V × V) := (setC G C₁ C₂ x y).image fun z ↦ (z, wOf z)
    have hdC : Disjoint P₀ PC := by
      rw [Finset.disjoint_right]; rintro _ hPC hP₀
      rcases Finset.mem_image.1 hPC with ⟨z, hz, rfl⟩
      simp only [P₀, Finset.mem_union, Finset.mem_singleton] at hP₀
      rcases hP₀ with hxy | hB | hD
      · exact (hwOf z hz).2.1 (Prod.mk.inj hxy).1
      · rcases Finset.mem_image.1 hB with ⟨z', hz', heq⟩
        exact (hwOf z hz).2.2.1 ((Prod.mk.inj heq).1 ▸ hz')
      · rcases Finset.mem_image.1 hD with ⟨w, _, heq⟩
        exact (hwOf z hz).2.1 (Prod.mk.inj heq).1.symm
    have hcard : (P₀ ∪ PC).card =
        1 + (setB G C₁ x y).card + (setD G C₂ x y).card + (setC G C₁ C₂ x y).card := by
      rw [Finset.card_union_of_disjoint hdC, hP₀_card,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    rw [← hcard]
    refine card_le_intercommunityEdgesBetween_of_pairs G hdisj (P₀ ∪ PC) fun p hp ↦ ?_
    rcases Finset.mem_union.1 hp with hp0 | hpC
    · exact hP₀_valid p hp0
    · rcases Finset.mem_image.1 hpC with ⟨z, hz, rfl⟩
      exact ⟨(hwOf z hz).1, (hwOf z hz).2.2.2.1, (hwOf z hz).2.2.2.2⟩
  have hE_bound : 1 + (setB G C₁ x y).card + (setD G C₂ x y).card + (setE G C₁ C₂ x y).card ≤
      (intercommunityEdgesBetween G C₁ C₂).card := by
    let zOf : V → V := fun w ↦ if h : ∃ z ∈ C₁, G.Adj z w then Classical.choose h else x
    have hzOf : ∀ w ∈ setE G C₁ C₂ x y,
        w ∈ C₂ ∧ w ≠ y ∧ w ∉ setD G C₂ x y ∧ zOf w ∈ C₁ ∧ G.Adj (zOf w) w := fun w hw ↦ by
      simp only [setE, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase] at hw
      have hex : ∃ z ∈ C₁, G.Adj z w := hw.2; have hspec := Classical.choose_spec hex
      have hz : zOf w = Classical.choose hex := by simp only [zOf, hex, ↓reduceDIte]
      exact ⟨hw.1.1.2, hw.1.1.1, hw.1.2, hz.symm ▸ hspec.1, hz.symm ▸ hspec.2⟩
    let PE : Finset (V × V) := (setE G C₁ C₂ x y).image fun w ↦ (zOf w, w)
    have hdE : Disjoint P₀ PE := by
      rw [Finset.disjoint_right]; rintro _ hPE hP₀
      rcases Finset.mem_image.1 hPE with ⟨w, hw, rfl⟩
      simp only [P₀, Finset.mem_union, Finset.mem_singleton] at hP₀
      rcases hP₀ with hxy | hB | hD
      · exact (hzOf w hw).2.1 (Prod.mk.inj hxy).2
      · rcases Finset.mem_image.1 hB with ⟨z, _, heq⟩
        exact (hzOf w hw).2.1 (Prod.mk.inj heq).2.symm
      · rcases Finset.mem_image.1 hD with ⟨w', hw', heq⟩
        exact (hzOf w hw).2.2.1 ((Prod.mk.inj heq).2 ▸ hw')
    have hcard : (P₀ ∪ PE).card =
        1 + (setB G C₁ x y).card + (setD G C₂ x y).card + (setE G C₁ C₂ x y).card := by
      rw [Finset.card_union_of_disjoint hdE, hP₀_card,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    rw [← hcard]
    refine card_le_intercommunityEdgesBetween_of_pairs G hdisj (P₀ ∪ PE) fun p hp ↦ ?_
    rcases Finset.mem_union.1 hp with hp0 | hpE
    · exact hP₀_valid p hp0
    · rcases Finset.mem_image.1 hpE with ⟨w, hw, rfl⟩
      exact ⟨(hzOf w hw).2.2.2.1, (hzOf w hw).1, (hzOf w hw).2.2.2.2⟩
  omega

/-- **Equation (8b) (`card_intercommunityEdgesOutside_ge`, Section 4, p. 9)**:
$k_2 \ge 2|G| + |H| + |I| + |J| + |K|$. -/
theorem card_intercommunityEdgesOutside_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂) {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) :
    2 * (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card + (setI G C₁ C₂ x y).card +
      (setJ G C₁ C₂ x y).card + (setK G C₁ C₂ x y).card ≤
        (intercommunityEdgesOutside G C₁ C₂).card := by
  classical
  let vOfJ : V → V := fun z ↦ if h : ∃ v ∈ setC3 C₁ C₂, G.Adj z v then Classical.choose h else x
  have hvOfJ : ∀ z ∈ setJ G C₁ C₂ x y,
      z ∈ C₁ ∧ z ≠ x ∧ vOfJ z ∈ setC3 C₁ C₂ ∧ G.Adj z (vOfJ z) := fun z hz ↦ by
    simp only [setJ, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase] at hz
    have hex : ∃ v ∈ setC3 C₁ C₂, G.Adj z v := hz.2; have hspec := Classical.choose_spec hex
    have hv : vOfJ z = Classical.choose hex := by simp only [vOfJ, hex, ↓reduceDIte]
    exact ⟨hz.1.1.1.2, hz.1.1.1.1, hv.symm ▸ hspec.1, hv.symm ▸ hspec.2⟩
  let vOfK : V → V := fun w ↦ if h : ∃ v ∈ setC3 C₁ C₂, G.Adj w v then Classical.choose h else y
  have hvOfK : ∀ w ∈ setK G C₁ C₂ x y,
      w ∈ C₂ ∧ w ≠ y ∧ vOfK w ∈ setC3 C₁ C₂ ∧ G.Adj w (vOfK w) := fun w hw ↦ by
    simp only [setK, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase] at hw
    have hex : ∃ v ∈ setC3 C₁ C₂, G.Adj w v := hw.2; have hspec := Classical.choose_spec hex
    have hv : vOfK w = Classical.choose hex := by simp only [vOfK, hex, ↓reduceDIte]
    exact ⟨hw.1.1.1.2, hw.1.1.1.1, hv.symm ▸ hspec.1, hv.symm ▸ hspec.2⟩
  let Px : Finset (V × V) := (setG G C₁ C₂ x y ∪ setH G C₁ C₂ x y).image fun v ↦ (x, v)
  let Py : Finset (V × V) := (setG G C₁ C₂ x y ∪ setI G C₁ C₂ x y).image fun v ↦ (y, v)
  let PJ : Finset (V × V) := (setJ G C₁ C₂ x y).image fun z ↦ (z, vOfJ z)
  let PK : Finset (V × V) := (setK G C₁ C₂ x y).image fun w ↦ (w, vOfK w)
  let P : Finset (V × V) := ((Px ∪ Py) ∪ PJ) ∪ PK
  have hfst_x : ∀ p ∈ Px, p.1 = x := by
    rintro _ hp; rcases Finset.mem_image.1 hp with ⟨_, _, rfl⟩; rfl
  have hfst_y : ∀ p ∈ Py, p.1 = y := by
    rintro _ hp; rcases Finset.mem_image.1 hp with ⟨_, _, rfl⟩; rfl
  have hfst_J : ∀ p ∈ PJ, p.1 ∈ C₁ ∧ p.1 ≠ x := by
    rintro _ hp; rcases Finset.mem_image.1 hp with ⟨z, hz, rfl⟩
    exact ⟨(hvOfJ z hz).1, (hvOfJ z hz).2.1⟩
  have hfst_K : ∀ p ∈ PK, p.1 ∈ C₂ ∧ p.1 ≠ y := by
    rintro _ hp; rcases Finset.mem_image.1 hp with ⟨w, hw, rfl⟩
    exact ⟨(hvOfK w hw).1, (hvOfK w hw).2.1⟩
  have hxy_ne : x ≠ y := fun h ↦ Finset.disjoint_left.1 hdisj hx (h ▸ hy)
  have hd_xy : Disjoint Px Py := Finset.disjoint_left.2 fun p h1 h2 ↦
    hxy_ne ((hfst_x p h1).symm.trans (hfst_y p h2))
  have hd_xyJ : Disjoint (Px ∪ Py) PJ := Finset.disjoint_right.2 fun p hJ hxy ↦ by
    rcases Finset.mem_union.1 hxy with hx' | hy'
    · exact (hfst_J p hJ).2 (hfst_x p hx')
    · exact Finset.disjoint_left.1 hdisj (hfst_J p hJ).1 ((hfst_y p hy') ▸ hy)
  have hd_xyJK : Disjoint ((Px ∪ Py) ∪ PJ) PK := Finset.disjoint_right.2 fun p hK hxyJ ↦ by
    simp only [Finset.mem_union] at hxyJ; rcases hxyJ with (hx' | hy') | hJ
    · exact Finset.disjoint_left.1 hdisj ((hfst_x p hx') ▸ hx) (hfst_K p hK).1
    · exact (hfst_K p hK).2 (hfst_y p hy')
    · exact Finset.disjoint_left.1 hdisj (hfst_J p hJ).1 (hfst_K p hK).1
  have hdGH : Disjoint (setG G C₁ C₂ x y) (setH G C₁ C₂ x y) :=
    Finset.disjoint_left.2 fun v hvG hvH ↦ ((Finset.mem_filter.1 hvH).1 |> Finset.mem_sdiff.1).2 hvG
  have hdGI : Disjoint (setG G C₁ C₂ x y) (setI G C₁ C₂ x y) :=
    Finset.disjoint_left.2 fun v hvG hvI ↦ ((Finset.mem_filter.1 hvI).1 |> Finset.mem_sdiff.1).2 hvG
  have hcard : P.card = 2 * (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card +
      (setI G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card + (setK G C₁ C₂ x y).card := by
    dsimp only [P]
    rw [Finset.card_union_of_disjoint hd_xyJK, Finset.card_union_of_disjoint hd_xyJ,
      Finset.card_union_of_disjoint hd_xy,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_union_of_disjoint hdGH, Finset.card_union_of_disjoint hdGI]; omega
  rw [← hcard]
  have hP_valid : ∀ p ∈ P, p.1 ∈ C₁ ∪ C₂ ∧ p.2 ∈ setC3 C₁ C₂ ∧ G.Adj p.1 p.2 := by
    intro p hp; simp only [P, Finset.mem_union] at hp; rcases hp with ((hx' | hy') | hJ) | hK
    · rcases Finset.mem_image.1 hx' with ⟨v, hv, rfl⟩; rcases Finset.mem_union.1 hv with hG | hH
      · exact ⟨Finset.mem_union_left _ hx, (Finset.mem_filter.1 hG).1, (Finset.mem_filter.1 hG).2.1⟩
      · exact ⟨Finset.mem_union_left _ hx, Finset.sdiff_subset (Finset.mem_filter.1 hH).1,
          (Finset.mem_filter.1 hH).2⟩
    · rcases Finset.mem_image.1 hy' with ⟨v, hv, rfl⟩; rcases Finset.mem_union.1 hv with hG | hI
      · exact ⟨Finset.mem_union_right _ hy,
          (Finset.mem_filter.1 hG).1, (Finset.mem_filter.1 hG).2.2⟩
      · exact ⟨Finset.mem_union_right _ hy, Finset.sdiff_subset (Finset.mem_filter.1 hI).1,
          (Finset.mem_filter.1 hI).2⟩
    · rcases Finset.mem_image.1 hJ with ⟨z, hz, rfl⟩
      exact ⟨Finset.mem_union_left _ (hvOfJ z hz).1, (hvOfJ z hz).2.2.1, (hvOfJ z hz).2.2.2⟩
    · rcases Finset.mem_image.1 hK with ⟨w, hw, rfl⟩
      exact ⟨Finset.mem_union_right _ (hvOfK w hw).1, (hvOfK w hw).2.2.1, (hvOfK w hw).2.2.2⟩
  let emb : (V × V) → Sym2 V := fun p ↦ s(p.1, p.2)
  have hinj : Set.InjOn emb P := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; have h1_mem := (hP_valid p₁ hp₁).1; have h2_mem := mem_setC3.1 (hP_valid p₂ hp₂).2.1
      rw [h1] at h1_mem; exact (Finset.mem_union.1 h1_mem).elim h2_mem.1 h2_mem.2
  rw [← Finset.card_image_of_injOn hinj]; refine Finset.card_le_card fun e he ↦ ?_
  rcases Finset.mem_image.1 he with ⟨p, hp, rfl⟩; rcases hP_valid p hp with ⟨hp1, hp2, hadj⟩
  exact (mem_intercommunityEdgesOutside G C₁ C₂ _).2
    ⟨SimpleGraph.mem_edgeFinset.2 hadj, p.1, hp1, p.2, by simpa [setC3] using hp2, rfl⟩

/-- **Equation (9) (`card_incidentIntercommunityEdges_ge`, Section 4, p. 9)**:
$k = k_1 + k_2 \ge 1 + |B| + |D| + \max(|C|, |E|) + 2|G| + |H| + |I| + |J| + |K|$. -/
theorem card_incidentIntercommunityEdges_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    1 + (setB G C₁ x y).card + (setD G C₂ x y).card +
      max (setC G C₁ C₂ x y).card (setE G C₁ C₂ x y).card +
      2 * (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card + (setI G C₁ C₂ x y).card +
      (setJ G C₁ C₂ x y).card + (setK G C₁ C₂ x y).card ≤
        (incidentIntercommunityEdges G C₁ C₂).card := by
  rw [card_incidentIntercommunityEdges_eq_add G C₁ C₂]
  have h1 := card_intercommunityEdgesBetween_ge G hdisj hx hy hadj
  have h2 := card_intercommunityEdgesOutside_ge G hdisj hx hy; omega

/-- **Equation (10) (`degree_x_le_card_add_A`, Section 4, p. 9)**: $d_x \le k + |A|$. -/
theorem degree_x_le_card_add_A (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    G.degree x ≤ (incidentIntercommunityEdges G C₁ C₂).card + (setA G C₁ C₂ x y).card := by
  have := card_incidentIntercommunityEdges_ge G hdisj hx hy hadj
  have := card_C1_decomp G C₁ C₂ hx y; have := degree_x_eq G hC₁ hdisj hx hy hadj; omega

/-- **Equation (11) (`degree_y_le_card_add_F`, Section 4, p. 9)**: $d_y \le k + |F|$. -/
theorem degree_y_le_card_add_F (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₂ : IsCommunity G C₂) (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    G.degree y ≤ (incidentIntercommunityEdges G C₁ C₂).card + (setF G C₁ C₂ x y).card := by
  have := card_incidentIntercommunityEdges_ge G hdisj hx hy hadj
  have := card_C2_decomp G C₁ C₂ x hy; have := degree_y_eq G hC₂ hdisj hx hy hadj; omega

omit [DecidableEq V] in
/-- **Degree bounds (`degree_x_ge_card`, `degree_y_ge_card`, `degree_x_add_degree_y_le`,
Section 4, p. 9)**: $d_x \ge |C_1|$, $d_y \ge |C_2|$, and $d_x + d_y \le |C_1| + |C_2| + k - 1$. -/
theorem degree_x_ge_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) : C₁.card ≤ G.degree x := by
  classical have := degree_x_eq G hC₁ hdisj hx hy hadj; omega

omit [DecidableEq V] in
theorem degree_y_ge_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₂ : IsCommunity G C₂) (hdisj : Disjoint C₁ C₂) {x y : V}
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) : C₂.card ≤ G.degree y := by
  classical have := degree_y_eq G hC₂ hdisj hx hy hadj; omega

theorem degree_x_add_degree_y_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    G.degree x + G.degree y ≤
      C₁.card + C₂.card + (incidentIntercommunityEdges G C₁ C₂).card - 1 := by
  have := card_incidentIntercommunityEdges_ge G hdisj hx hy hadj
  have := degree_x_eq G hC₁ hdisj hx hy hadj; have := degree_y_eq G hC₂ hdisj hx hy hadj; omega

end Papers.arxiv_2407_06197

end

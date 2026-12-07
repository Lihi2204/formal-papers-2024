module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Nir Lev, Máté
   Matolcsi, "Maximality and completeness of orthogonal exponentials on the cube",
   arXiv:2410.12387v1, https://arxiv.org/abs/2410.12387v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12387.CubeOrthogonality

/-!
# Maximal Incomplete Orthogonal Set in Three Dimensions (`sec:thick`)

Formalizes §3 (`sec:thick`) of Kolountzakis–Lev–Matolcsi (`arXiv:2410.12387`), constructing a
thick maximal incomplete orthogonal exponential set $\Lambda = A \cup B \subset \mathbb{R}^3$ for
the closed centered unit cube $Q = [-\frac{1}{2}, \frac{1}{2}]^3$ with uniform density $1$.

## Main declarations

* `MeasureTheory.thickSetA`, `MeasureTheory.thickSetB`, `MeasureTheory.thickLambda`: the three-line
  set $A$, the nonzero-coordinate integer lattice $B = (\mathbb{Z} \setminus \{0\})^3$, and their
  union $\Lambda = A \cup B$.
* `MeasureTheory.disjoint_thickSetA_thickSetB`: disjointness of $A$ and $B$ for non-integer
  $\alpha, \beta, \gamma$.
* `MeasureTheory.isOrthogonalExpSet_thickLambda`: orthogonality of $E(\Lambda)$ on $Q$.
* `MeasureTheory.exists_coord_eq_zero_of_sub_thickSetB`: Lemma `lem:DBZ`, showing that
  $s - B \subseteq G$ forces at least one coordinate of $s$ to be zero.
* `MeasureTheory.isMaximalOrthogonalExpSet_thickLambda`: maximality of $\Lambda$ for non-integer
  $\alpha, \beta, \gamma$.
* `MeasureTheory.not_isSpectrumExpSet_thickLambda`: direct Parseval-sum proof that $\Lambda$ is not
  a spectrum of $Q$, evaluating `spectralSum` at $(0, -\beta, -\gamma)$.
* `MeasureTheory.hasUniformDensity_one_thickLambda`: uniform density $1$ of $\Lambda$.
* `MeasureTheory.exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_finThree`: Theorem
  `thm:thick`, existence of a maximal incomplete orthogonal exponential set in $\mathbb{R}^3$.

## Source correspondence

* `main.tex` (`arXiv:2410.12387v2`): §3 (`\label{sec:thick}`, lines
  388–517, including `\label{lem:DBZ}` and `\label{thm:thick}`) and the uniform density $1$ remark
  in §4 (lines 530–537).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2410_12387

namespace MeasureTheory

/-! ### 1. Definition of $\Lambda = A \cup B$ and disjointness -/

section Definitions

/-- The three-line set $A \subset \mathbb{R}^3$ consisting of all points
$(0, \beta - k, \gamma)$, $(\alpha, 0, \gamma - k)$, and $(\alpha - k, \beta, 0)$ for
nonzero integers $k \in \mathbb{Z} \setminus \{0\}$. -/
def thickSetA (α β γ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ k : ℤ, k ≠ 0 ∧
    (x = WithLp.toLp 2 ![0, β - k, γ] ∨
      x = WithLp.toLp 2 ![α, 0, γ - k] ∨
      x = WithLp.toLp 2 ![α - k, β, 0])}

lemma thickSetA_def (α β γ : ℝ) :
    thickSetA α β γ = {x : EuclideanSpace ℝ (Fin 3) | ∃ k : ℤ, k ≠ 0 ∧
      (x = WithLp.toLp 2 ![0, β - k, γ] ∨
        x = WithLp.toLp 2 ![α, 0, γ - k] ∨
        x = WithLp.toLp 2 ![α - k, β, 0])} := rfl

@[simp, grind =] lemma mem_thickSetA_iff {α β γ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ thickSetA α β γ ↔ ∃ k : ℤ, k ≠ 0 ∧
      (x = WithLp.toLp 2 ![0, β - k, γ] ∨
        x = WithLp.toLp 2 ![α, 0, γ - k] ∨
        x = WithLp.toLp 2 ![α - k, β, 0]) := Iff.rfl

/-- The set $B = (\mathbb{Z} \setminus \{0\})^3 \subset \mathbb{R}^3$ of integer vectors with
all coordinates nonzero. -/
def thickSetB : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, ∃ k : ℤ, k ≠ 0 ∧ x i = (k : ℝ)}

lemma thickSetB_def :
    thickSetB = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, ∃ k : ℤ, k ≠ 0 ∧ x i = (k : ℝ)} :=
  rfl

@[simp, grind =] lemma mem_thickSetB_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ thickSetB ↔ ∀ i : Fin 3, ∃ k : ℤ, k ≠ 0 ∧ x i = (k : ℝ) := Iff.rfl

/-- The thick orthogonal frequency set $\Lambda = A \cup B \subset \mathbb{R}^3$. -/
def thickLambda (α β γ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  thickSetA α β γ ∪ thickSetB

lemma thickLambda_def (α β γ : ℝ) :
    thickLambda α β γ = thickSetA α β γ ∪ thickSetB := rfl

@[simp, grind =] lemma mem_thickLambda_iff {α β γ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ thickLambda α β γ ↔ x ∈ thickSetA α β γ ∨ x ∈ thickSetB := Iff.rfl

/-- When $\alpha, \beta, \gamma \notin \mathbb{Z}$, the sets $A$ and $B$ are disjoint. -/
theorem disjoint_thickSetA_thickSetB {α β γ : ℝ}
    (hα : ∀ k : ℤ, α ≠ k) (hβ : ∀ k : ℤ, β ≠ k) (hγ : ∀ k : ℤ, γ ≠ k) :
    Disjoint (thickSetA α β γ) thickSetB := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  rw [mem_thickSetA_iff] at hxA
  rw [mem_thickSetB_iff] at hxB
  obtain ⟨k, _, rfl | rfl | rfl⟩ := hxA
  · obtain ⟨m, _, hm⟩ := hxB 2
    exact hγ m hm
  · obtain ⟨m, _, hm⟩ := hxB 0
    exact hα m hm
  · obtain ⟨m, _, hm⟩ := hxB 1
    exact hβ m hm

end Definitions

/-! ### 2. Orthogonality of $\Lambda = A \cup B$ -/

section Orthogonality

private lemma mem_cubeZeroSet_of_coord_int {ξ : EuclideanSpace ℝ (Fin 3)} (j : Fin 3) {k : ℤ}
    (hk : k ≠ 0) (hj : ξ j = (k : ℝ)) : ξ ∈ cubeZeroSet 3 :=
  mem_cubeZeroSet_iff.mpr ⟨j, k, hk, hj⟩

private lemma thickSetA_sub_thickSetB_mem_cubeZeroSet {α β γ : ℝ}
    {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ thickSetA α β γ) (hb : b ∈ thickSetB) :
    a - b ∈ cubeZeroSet 3 := by
  rw [mem_thickSetA_iff] at ha
  rw [mem_thickSetB_iff] at hb
  obtain ⟨_, _, rfl | rfl | rfl⟩ := ha
  · obtain ⟨m, hm, hm0⟩ := hb 0
    exact mem_cubeZeroSet_of_coord_int 0 (neg_ne_zero.mpr hm) (by
      rw [PiLp.sub_apply, hm0]; change (0 : ℝ) - m = ((-m : ℤ) : ℝ); push_cast; ring)
  · obtain ⟨m, hm, hm1⟩ := hb 1
    exact mem_cubeZeroSet_of_coord_int 1 (neg_ne_zero.mpr hm) (by
      rw [PiLp.sub_apply, hm1]; change (0 : ℝ) - m = ((-m : ℤ) : ℝ); push_cast; ring)
  · obtain ⟨m, hm, hm2⟩ := hb 2
    exact mem_cubeZeroSet_of_coord_int 2 (neg_ne_zero.mpr hm) (by
      rw [PiLp.sub_apply, hm2]; change (0 : ℝ) - m = ((-m : ℤ) : ℝ); push_cast; ring)

private lemma thickSetA_sub_thickSetA_mem_cubeZeroSet {α β γ : ℝ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin 3)} (ha₁ : a₁ ∈ thickSetA α β γ)
    (ha₂ : a₂ ∈ thickSetA α β γ) (hne : a₁ ≠ a₂) : a₁ - a₂ ∈ cubeZeroSet 3 := by
  rw [mem_thickSetA_iff] at ha₁ ha₂
  obtain ⟨k₁, hk₁, rfl | rfl | rfl⟩ := ha₁ <;> obtain ⟨k₂, hk₂, rfl | rfl | rfl⟩ := ha₂
  · have hk : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (by rw [h])
    exact mem_cubeZeroSet_of_coord_int 1 hk (by simp [PiLp.sub_apply])
  · exact mem_cubeZeroSet_of_coord_int 2 hk₂ (by simp [PiLp.sub_apply])
  · exact mem_cubeZeroSet_of_coord_int 1 (neg_ne_zero.mpr hk₁) (by simp [PiLp.sub_apply])
  · exact mem_cubeZeroSet_of_coord_int 2 (neg_ne_zero.mpr hk₁) (by simp [PiLp.sub_apply])
  · have hk : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (by rw [h])
    exact mem_cubeZeroSet_of_coord_int 2 hk (by simp [PiLp.sub_apply])
  · exact mem_cubeZeroSet_of_coord_int 0 hk₂ (by simp [PiLp.sub_apply])
  · exact mem_cubeZeroSet_of_coord_int 1 hk₂ (by simp [PiLp.sub_apply])
  · exact mem_cubeZeroSet_of_coord_int 0 (neg_ne_zero.mpr hk₁) (by simp [PiLp.sub_apply])
  · have hk : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (by rw [h])
    exact mem_cubeZeroSet_of_coord_int 0 hk (by simp [PiLp.sub_apply])

private lemma thickSetB_sub_thickSetB_mem_cubeZeroSet
    {b₁ b₂ : EuclideanSpace ℝ (Fin 3)} (hb₁ : b₁ ∈ thickSetB) (hb₂ : b₂ ∈ thickSetB)
    (hne : b₁ ≠ b₂) : b₁ - b₂ ∈ cubeZeroSet 3 := by
  have hcoord : ∃ j : Fin 3, b₁ j ≠ b₂ j := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  obtain ⟨j, hj⟩ := hcoord
  obtain ⟨m₁, _, hm₁⟩ := (mem_thickSetB_iff.mp hb₁) j
  obtain ⟨m₂, _, hm₂⟩ := (mem_thickSetB_iff.mp hb₂) j
  have hm : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hj (by rw [hm₁, hm₂, h])
  exact mem_cubeZeroSet_of_coord_int j hm (by rw [PiLp.sub_apply, hm₁, hm₂]; push_cast; ring)

/-- The exponential system $E(\Lambda)$ is orthogonal on the closed centered unit cube
$Q = [-\frac{1}{2}, \frac{1}{2}]^3$. -/
theorem isOrthogonalExpSet_thickLambda (α β γ : ℝ) :
    IsOrthogonalExpSet (closedCenteredCube 3) (thickLambda α β γ) := by
  rw [isOrthogonalExpSet_closedCenteredCube_iff]
  intro l₁ hl₁ l₂ hl₂ hne
  rw [mem_thickLambda_iff] at hl₁ hl₂
  rcases hl₁ with hl₁ | hl₁ <;> rcases hl₂ with hl₂ | hl₂
  · exact thickSetA_sub_thickSetA_mem_cubeZeroSet hl₁ hl₂ hne
  · exact thickSetA_sub_thickSetB_mem_cubeZeroSet hl₁ hl₂
  · exact neg_mem_cubeZeroSet_iff.mp (by
      simpa [neg_sub] using thickSetA_sub_thickSetB_mem_cubeZeroSet hl₂ hl₁)
  · exact thickSetB_sub_thickSetB_mem_cubeZeroSet hl₁ hl₂ hne

end Orthogonality

/-! ### 3. Lemma `lem:DBZ` and maximality of $\Lambda$ -/

section Maximality

/-- If $s \in \mathbb{R}^3$ satisfies $s - B \subseteq G$, then at least one coordinate of $s$ is
zero. -/
theorem exists_coord_eq_zero_of_sub_thickSetB {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ∀ b ∈ thickSetB, s - b ∈ cubeZeroSet 3) : ∃ i : Fin 3, s i = 0 := by
  classical
  by_contra hne
  push Not at hne
  let c : Fin 3 → ℤ := fun i ↦
    if h : ∃ k : ℤ, k ≠ 0 ∧ s i = (k : ℝ) then h.choose else 1
  have hc_ne : ∀ i : Fin 3, c i ≠ 0 := fun i ↦ by
    dsimp only [c]
    split_ifs with h
    · exact h.choose_spec.1
    · exact one_ne_zero
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ (c i : ℝ))
  have hb : b ∈ thickSetB := mem_thickSetB_iff.mpr fun i ↦ ⟨c i, hc_ne i, rfl⟩
  obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp (hs b hb)
  rw [PiLp.sub_apply] at hjm
  by_cases hj : ∃ k : ℤ, k ≠ 0 ∧ s j = (k : ℝ)
  · have hbj : b j = s j := by
      change (c j : ℝ) = s j
      dsimp only [c]
      split_ifs with h
      · exact h.choose_spec.2.symm
      · exact absurd hj h
    rw [hbj, sub_self] at hjm
    exact hm (Int.cast_eq_zero.mp hjm.symm)
  · have hbj : b j = 1 := by
      change (c j : ℝ) = 1
      dsimp only [c]
      split_ifs with h
      · exact absurd h hj
      · simp
    rw [hbj] at hjm
    have hsj : s j = ((m + 1 : ℤ) : ℝ) := by push_cast at hjm ⊢; linarith
    have hm1 : m + 1 ≠ 0 := fun h0 ↦ hne j (by rw [hsj, h0, Int.cast_zero])
    exact hj ⟨m + 1, hm1, hsj⟩

private lemma eq_zero_of_forall_ne_zero_add_int {t : ℝ}
    (ht : ∀ k : ℤ, k ≠ 0 → ∃ m : ℤ, m ≠ 0 ∧ t + (k : ℝ) = (m : ℝ)) : t = 0 := by
  obtain ⟨m, _, hm⟩ := ht 1 one_ne_zero
  let n : ℤ := m - 1
  have htn : t = (n : ℝ) := by dsimp only [n]; push_cast at hm ⊢; linarith
  by_cases hn : n = 0
  · rw [htn, hn, Int.cast_zero]
  · obtain ⟨r, hr, htr⟩ := ht (-n) (neg_ne_zero.mpr hn)
    rw [htn, Int.cast_neg, add_neg_cancel] at htr
    exact absurd (Int.cast_eq_zero.mp htr.symm) hr

private lemma not_forall_sub_mem_cubeZeroSet_of_coord_zero
    {a b c : ℝ} (x y : ℝ)
    (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k) (hc : ∀ k : ℤ, c ≠ k)
    (h1 : ∀ k : ℤ, k ≠ 0 → (∃ m : ℤ, m ≠ 0 ∧ x - (b - k) = m) ∨
      (∃ m : ℤ, m ≠ 0 ∧ y - c = m))
    (h2 : ∀ k : ℤ, k ≠ 0 → (∃ m : ℤ, m ≠ 0 ∧ -a = m) ∨
      (∃ m : ℤ, m ≠ 0 ∧ x = m) ∨ (∃ m : ℤ, m ≠ 0 ∧ y - (c - k) = m))
    (h3 : (∃ m : ℤ, m ≠ 0 ∧ -(a - 1) = m) ∨
      (∃ m : ℤ, m ≠ 0 ∧ x - b = m) ∨ (∃ m : ℤ, m ≠ 0 ∧ y = m)) : False := by
  by_cases hy : ∃ l : ℤ, l ≠ 0 ∧ y - c = l
  · obtain ⟨l, hl, hyl⟩ := hy
    rcases h2 (-l) (neg_ne_zero.mpr hl) with ⟨m, _, hm⟩ | ⟨m, _, hm⟩ | ⟨m, hm, hmy⟩
    · exact ha (-m) (by push_cast; linarith)
    · rcases h3 with ⟨r, _, hr⟩ | ⟨r, _, hr⟩ | ⟨r, _, hr⟩
      · exact ha (1 - r) (by push_cast; linarith)
      · exact hb (m - r) (by push_cast; linarith)
      · exact hc (r - l) (by push_cast; linarith)
    · rw [Int.cast_neg] at hmy
      have h0 : (0 : ℝ) = (m : ℝ) := by linarith
      exact hm (Int.cast_eq_zero.mp h0.symm)
  · have hx_int : ∀ k : ℤ, k ≠ 0 → ∃ m : ℤ, m ≠ 0 ∧ (x - b) + (k : ℝ) = (m : ℝ) := fun k hk ↦ by
      rcases h1 k hk with ⟨m, hm, hmx⟩ | hy'
      · exact ⟨m, hm, by linarith⟩
      · exact absurd hy' hy
    have hxb : x = b := sub_eq_zero.mp (eq_zero_of_forall_ne_zero_add_int hx_int)
    have hy_int : ∀ k : ℤ, k ≠ 0 → ∃ m : ℤ, m ≠ 0 ∧ (y - c) + (k : ℝ) = (m : ℝ) := fun k hk ↦ by
      rcases h2 k hk with ⟨m, _, hm⟩ | ⟨m, _, hm⟩ | ⟨m, hm, hmy⟩
      · exact absurd (by push_cast; linarith : a = ((-m : ℤ) : ℝ)) (ha (-m))
      · exact absurd (by rw [← hxb, hm] : b = (m : ℝ)) (hb m)
      · exact ⟨m, hm, by linarith⟩
    have hyc : y = c := sub_eq_zero.mp (eq_zero_of_forall_ne_zero_add_int hy_int)
    rcases h3 with ⟨r, _, hr⟩ | ⟨r, hr, hrx⟩ | ⟨r, _, hr⟩
    · exact ha (1 - r) (by push_cast; linarith)
    · rw [hxb, sub_self] at hrx
      exact hr (Int.cast_eq_zero.mp hrx.symm)
    · exact hc r (by rw [← hyc, hr])

/-- When $\alpha, \beta, \gamma \notin \mathbb{Z}$, $\Lambda = A \cup B$ is a maximal orthogonal
exponential set for the closed centered unit cube $Q = [-\frac{1}{2}, \frac{1}{2}]^3$. -/
theorem isMaximalOrthogonalExpSet_thickLambda {α β γ : ℝ}
    (hα : ∀ k : ℤ, α ≠ k) (hβ : ∀ k : ℤ, β ≠ k) (hγ : ∀ k : ℤ, γ ≠ k) :
    IsMaximalOrthogonalExpSet (closedCenteredCube 3) (thickLambda α β γ) := by
  rw [isMaximalOrthogonalExpSet_closedCenteredCube_iff]
  refine ⟨isOrthogonalExpSet_thickLambda α β γ, fun s _ hs ↦ ?_⟩
  have hsB : ∀ b ∈ thickSetB, s - b ∈ cubeZeroSet 3 :=
    fun b hb ↦ hs b (mem_thickLambda_iff.mpr (Or.inr hb))
  obtain ⟨i, hi⟩ := exists_coord_eq_zero_of_sub_thickSetB hsB
  fin_cases i
  · have hi0 : s 0 = 0 := hi
    refine not_forall_sub_mem_cubeZeroSet_of_coord_zero (s 1) (s 2) hα hβ hγ ?_ ?_ ?_
    · intro k hk
      obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thickLambda_iff.mpr (Or.inl (mem_thickSetA_iff.mpr ⟨k, hk, Or.inl rfl⟩))))
      rw [PiLp.sub_apply] at hjm
      fin_cases j
      · change s 0 - 0 = (m : ℝ) at hjm; rw [hi0, sub_zero] at hjm
        exact absurd (Int.cast_eq_zero.mp hjm.symm) hm
      · exact Or.inl ⟨m, hm, hjm⟩
      · exact Or.inr ⟨m, hm, hjm⟩
    · intro k hk
      obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thickLambda_iff.mpr
          (Or.inl (mem_thickSetA_iff.mpr ⟨k, hk, Or.inr (Or.inl rfl)⟩))))
      rw [PiLp.sub_apply] at hjm
      fin_cases j
      · exact Or.inl ⟨m, hm, by
          change s 0 - α = (m : ℝ) at hjm; rw [hi0, zero_sub] at hjm; exact hjm⟩
      · exact Or.inr (Or.inl ⟨m, hm, by change s 1 - 0 = (m : ℝ) at hjm; linarith⟩)
      · exact Or.inr (Or.inr ⟨m, hm, hjm⟩)
    · obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thickLambda_iff.mpr
          (Or.inl (mem_thickSetA_iff.mpr ⟨1, one_ne_zero, Or.inr (Or.inr rfl)⟩))))
      rw [PiLp.sub_apply] at hjm
      fin_cases j
      · exact Or.inl ⟨m, hm, by
          change s 0 - (α - (1 : ℤ)) = (m : ℝ) at hjm
          rw [hi0, zero_sub, Int.cast_one] at hjm; exact hjm⟩
      · exact Or.inr (Or.inl ⟨m, hm, hjm⟩)
      · exact Or.inr (Or.inr ⟨m, hm, by change s 2 - 0 = (m : ℝ) at hjm; linarith⟩)
  · have hi1 : s 1 = 0 := hi
    refine not_forall_sub_mem_cubeZeroSet_of_coord_zero (s 2) (s 0) hβ hγ hα ?_ ?_ ?_
    · intro k hk
      obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thickLambda_iff.mpr
          (Or.inl (mem_thickSetA_iff.mpr ⟨k, hk, Or.inr (Or.inl rfl)⟩))))
      rw [PiLp.sub_apply] at hjm
      fin_cases j
      · exact Or.inr ⟨m, hm, hjm⟩
      · change s 1 - 0 = (m : ℝ) at hjm; rw [hi1, sub_zero] at hjm
        exact absurd (Int.cast_eq_zero.mp hjm.symm) hm
      · exact Or.inl ⟨m, hm, hjm⟩
    · intro k hk
      obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thickLambda_iff.mpr
          (Or.inl (mem_thickSetA_iff.mpr ⟨k, hk, Or.inr (Or.inr rfl)⟩))))
      rw [PiLp.sub_apply] at hjm
      fin_cases j
      · exact Or.inr (Or.inr ⟨m, hm, hjm⟩)
      · exact Or.inl ⟨m, hm, by
          change s 1 - β = (m : ℝ) at hjm; rw [hi1, zero_sub] at hjm; exact hjm⟩
      · exact Or.inr (Or.inl ⟨m, hm, by change s 2 - 0 = (m : ℝ) at hjm; linarith⟩)
    · obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thickLambda_iff.mpr
          (Or.inl (mem_thickSetA_iff.mpr ⟨1, one_ne_zero, Or.inl rfl⟩))))
      rw [PiLp.sub_apply] at hjm
      fin_cases j
      · exact Or.inr (Or.inr ⟨m, hm, by change s 0 - 0 = (m : ℝ) at hjm; linarith⟩)
      · exact Or.inl ⟨m, hm, by
          change s 1 - (β - (1 : ℤ)) = (m : ℝ) at hjm
          rw [hi1, zero_sub, Int.cast_one] at hjm; exact hjm⟩
      · exact Or.inr (Or.inl ⟨m, hm, hjm⟩)
  · have hi2 : s 2 = 0 := hi
    refine not_forall_sub_mem_cubeZeroSet_of_coord_zero (s 0) (s 1) hγ hα hβ ?_ ?_ ?_
    · intro k hk
      obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thickLambda_iff.mpr
          (Or.inl (mem_thickSetA_iff.mpr ⟨k, hk, Or.inr (Or.inr rfl)⟩))))
      rw [PiLp.sub_apply] at hjm
      fin_cases j
      · exact Or.inl ⟨m, hm, hjm⟩
      · exact Or.inr ⟨m, hm, hjm⟩
      · change s 2 - 0 = (m : ℝ) at hjm; rw [hi2, sub_zero] at hjm
        exact absurd (Int.cast_eq_zero.mp hjm.symm) hm
    · intro k hk
      obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thickLambda_iff.mpr (Or.inl (mem_thickSetA_iff.mpr ⟨k, hk, Or.inl rfl⟩))))
      rw [PiLp.sub_apply] at hjm
      fin_cases j
      · exact Or.inr (Or.inl ⟨m, hm, by change s 0 - 0 = (m : ℝ) at hjm; linarith⟩)
      · exact Or.inr (Or.inr ⟨m, hm, hjm⟩)
      · exact Or.inl ⟨m, hm, by
          change s 2 - γ = (m : ℝ) at hjm; rw [hi2, zero_sub] at hjm; exact hjm⟩
    · obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thickLambda_iff.mpr
          (Or.inl (mem_thickSetA_iff.mpr ⟨1, one_ne_zero, Or.inr (Or.inl rfl)⟩))))
      rw [PiLp.sub_apply] at hjm
      fin_cases j
      · exact Or.inr (Or.inl ⟨m, hm, hjm⟩)
      · exact Or.inr (Or.inr ⟨m, hm, by change s 1 - 0 = (m : ℝ) at hjm; linarith⟩)
      · exact Or.inl ⟨m, hm, by
          change s 2 - (γ - (1 : ℤ)) = (m : ℝ) at hjm
          rw [hi2, zero_sub, Int.cast_one] at hjm; exact hjm⟩

end Maximality

/-! ### 4. Direct incompleteness proof via `spectralSum` -/

section Incompleteness

private lemma tsum_sincBox_sub_int_sq (α : ℝ) :
    Summable (fun k : ℤ ↦ sincBox (α - k) ^ 2) ∧
      (∑' k : ℤ, sincBox (α - k) ^ 2) = 1 := by
  have hQ := (isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one.mp
    (isSpectrumExpSet_closedCenteredCube_range_zLatticeVec 1)) (finOneOfReal α)
  rw [spectralSum_def] at hQ
  let e : ℤ ≃ Set.range (zLatticeVec (d := 1)) :=
    (Equiv.neg ℤ).trans
      ((Equiv.funUnique (Fin 1) ℤ).symm.trans (Equiv.ofInjective _ (zLatticeVec_injective 1)))
  rw [← e.tsum_eq] at hQ
  have hterm : ∀ k : ℤ,
      ‖fourierMeasure (volume.restrict (closedCenteredCube 1)) (finOneOfReal α + (e k).1)‖ ^ 2 =
        sincBox (α - k) ^ 2 := fun k ↦ by
    rw [fourierMeasure_closedCenteredCube, Fin.prod_univ_one]
    have hcoord : (finOneOfReal α + (e k).1) 0 = α - k := by
      simp [e, PiLp.add_apply, zLatticeVec_apply, sub_eq_add_neg]
    rw [hcoord, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm] at hQ
  have hs : Summable (fun k : ℤ ↦ sincBox (α - k) ^ 2) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hQ
    norm_num at hQ
  exact ⟨hs, hQ⟩

/-- When $\alpha, \beta, \gamma \notin \mathbb{Z}$, $\Lambda = A \cup B$ is not a spectrum of the
closed centered unit cube $Q = [-\frac{1}{2}, \frac{1}{2}]^3$. -/
theorem not_isSpectrumExpSet_thickLambda {α β γ : ℝ}
    (hα : ∀ k : ℤ, α ≠ k) (hβ : ∀ k : ℤ, β ≠ k) (hγ : ∀ k : ℤ, γ ≠ k) :
    ¬ IsSpectrumExpSet (closedCenteredCube 3) (thickLambda α β γ) := by
  classical
  intro hspec
  let Q := closedCenteredCube 3
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict Q
  let ξ₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -β, -γ]
  have hQ := (isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one.mp hspec) ξ₀
  have hsumm : Summable (fun l : thickLambda α β γ ↦ ‖fourierMeasure μ (ξ₀ + l.1)‖ ^ 2) :=
    summable_of_spectralSum_eq_one hQ
  rw [spectralSum_def] at hQ
  have hdisj := disjoint_thickSetA_thickSetB hα hβ hγ
  let eUnion : thickSetA α β γ ⊕ thickSetB ≃ thickLambda α β γ := (Equiv.Set.union hdisj).symm
  rw [← eUnion.tsum_eq] at hQ
  have hsumm_sum : Summable (fun s : thickSetA α β γ ⊕ thickSetB ↦
      ‖fourierMeasure μ (ξ₀ + (eUnion s).1)‖ ^ 2) :=
    (eUnion.summable_iff).mpr hsumm
  rw [Summable.tsum_sum (hsumm_sum.comp_injective Sum.inl_injective)
    (hsumm_sum.comp_injective Sum.inr_injective)] at hQ
  have hB0 : ∀ b : thickSetB, ‖fourierMeasure μ (ξ₀ + (eUnion (Sum.inr b)).1)‖ ^ 2 = 0 := by
    intro b
    have hb0 : ∃ m : ℤ, m ≠ 0 ∧ b.1 0 = (m : ℝ) := (mem_thickSetB_iff.mp b.2) 0
    obtain ⟨m, hm, hm0⟩ := hb0
    have hmem : ξ₀ + (eUnion (Sum.inr b)).1 ∈ cubeZeroSet 3 := by
      refine mem_cubeZeroSet_iff.mpr ⟨0, m, hm, ?_⟩
      change ξ₀ 0 + b.1 0 = (m : ℝ)
      rw [hm0]; change (0 : ℝ) + m = m; rw [zero_add]
    rw [fourierMeasure_closedCenteredCube_eq_zero_iff.mpr hmem, norm_zero, zero_pow two_ne_zero]
  simp_rw [hB0, tsum_zero, add_zero] at hQ
  let g : {k : ℤ // k ≠ 0} → thickSetA α β γ := fun k ↦
    ⟨WithLp.toLp 2 ![α - k.1, β, 0], mem_thickSetA_iff.mpr ⟨k.1, k.2, Or.inr (Or.inr rfl)⟩⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ heq ↦ by
    have h0 := congrArg (fun x : thickSetA α β γ ↦ x.1 0) heq
    change α - (k₁.1 : ℝ) = α - (k₂.1 : ℝ) at h0
    exact Subtype.ext (Int.cast_injective (sub_right_injective h0))
  have hsupp : Function.support
      (fun a : thickSetA α β γ ↦ ‖fourierMeasure μ (ξ₀ + (eUnion (Sum.inl a)).1)‖ ^ 2) ⊆
        Set.range g := by
    intro a ha
    rw [Function.mem_support] at ha
    obtain ⟨k, hk, ha_eq⟩ := mem_thickSetA_iff.mp a.2
    rcases ha_eq with h1 | h2 | h3
    · exfalso; apply ha
      have hmem : ξ₀ + (eUnion (Sum.inl a)).1 ∈ cubeZeroSet 3 := by
        refine mem_cubeZeroSet_iff.mpr ⟨1, -k, neg_ne_zero.mpr hk, ?_⟩
        change ξ₀ 1 + a.1 1 = ((-k : ℤ) : ℝ)
        rw [h1]; change -β + (β - k) = ((-k : ℤ) : ℝ); push_cast; ring
      rw [fourierMeasure_closedCenteredCube_eq_zero_iff.mpr hmem, norm_zero, zero_pow two_ne_zero]
    · exfalso; apply ha
      have hmem : ξ₀ + (eUnion (Sum.inl a)).1 ∈ cubeZeroSet 3 := by
        refine mem_cubeZeroSet_iff.mpr ⟨2, -k, neg_ne_zero.mpr hk, ?_⟩
        change ξ₀ 2 + a.1 2 = ((-k : ℤ) : ℝ)
        rw [h2]; change -γ + (γ - k) = ((-k : ℤ) : ℝ); push_cast; ring
      rw [fourierMeasure_closedCenteredCube_eq_zero_iff.mpr hmem, norm_zero, zero_pow two_ne_zero]
    · exact ⟨⟨k, hk⟩, Subtype.ext h3.symm⟩
  have htsum_A : (∑' a : thickSetA α β γ,
      ‖fourierMeasure μ (ξ₀ + (eUnion (Sum.inl a)).1)‖ ^ 2) =
      ∑' k : {k : ℤ // k ≠ 0}, sincBox (α - k.1) ^ 2 * sincBox γ ^ 2 := by
    rw [← Function.Injective.tsum_eq hg_inj hsupp]
    refine tsum_congr fun k ↦ ?_
    change ‖fourierMeasure μ (ξ₀ + (g k).1)‖ ^ 2 = _
    rw [fourierMeasure_closedCenteredCube, Fin.prod_univ_three]
    have h0 : (ξ₀ + (g k).1) 0 = α - k.1 := by
      change (0 : ℝ) + (α - k.1) = α - k.1; ring
    have h1 : (ξ₀ + (g k).1) 1 = 0 := by
      change -β + β = 0; ring
    have h2 : (ξ₀ + (g k).1) 2 = -γ := by
      change -γ + 0 = -γ; ring
    rw [h0, h1, h2, sincBox_zero, sincBox_neg, Complex.ofReal_one, mul_one,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [htsum_A, tsum_mul_right] at hQ
  obtain ⟨hs_int, hsum_int⟩ := tsum_sincBox_sub_int_sq α
  have hsplit := hs_int.sum_add_tsum_compl (s := ({0} : Finset ℤ))
  rw [Finset.sum_singleton, Int.cast_zero, sub_zero, hsum_int] at hsplit
  let eNe : {k : ℤ // k ≠ 0} ≃ ↥(({0} : Finset ℤ) : Set ℤ)ᶜ :=
    ⟨fun k ↦ ⟨k.1, by simp [k.2]⟩, fun k ↦ ⟨k.1, by simpa using k.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hsub_eq : (∑' k : {k : ℤ // k ≠ 0}, sincBox (α - k.1) ^ 2) = 1 - sincBox α ^ 2 := by
    rw [← eNe.tsum_eq] at hsplit
    change sincBox α ^ 2 + ∑' k : {k : ℤ // k ≠ 0}, sincBox (α - k.1) ^ 2 = 1 at hsplit
    linarith
  rw [hsub_eq] at hQ
  have hsincα : sincBox α ≠ 0 := by
    rw [ne_eq, sincBox_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hα k hk
  have hsincα_pos : 0 < sincBox α ^ 2 := sq_pos_of_ne_zero hsincα
  have h1_sub_nn : 0 ≤ 1 - sincBox α ^ 2 := by
    rw [← hsub_eq]
    exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hγ_le : sincBox γ ^ 2 ≤ 1 := by
    have h := abs_sincBox_le_one γ
    rw [← sq_abs]
    nlinarith [abs_nonneg (sincBox γ)]
  have hlt : (1 - sincBox α ^ 2) * sincBox γ ^ 2 < 1 :=
    (mul_le_of_le_one_right h1_sub_nn hγ_le).trans_lt (by linarith)
  linarith

end Incompleteness

/-! ### 5. Uniform density $1$ of $\Lambda = A \cup B$ and Theorem `thm:thick` -/

section UniformDensityAndMain

private lemma hasUniformDensity_of_subset_sdiff_zero {d : ℕ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hsub : S₂ ⊆ S₁) (h₁ : HasUniformDensity S₁ D) (hdiff : HasUniformDensity (S₁ \ S₂) 0) :
    HasUniformDensity S₂ D := by
  intro ε hε
  obtain ⟨R₁, hR₁, hbound₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂, hbound₂⟩ := hdiff (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, lt_max_iff.mpr (Or.inl hR₁), fun r hr x ↦ ?_⟩
  obtain ⟨hfin₁, hb₁⟩ := hbound₁ r ((le_max_left R₁ R₂).trans hr) x
  obtain ⟨hfin_d, hb_d⟩ := hbound₂ r ((le_max_right R₁ R₂).trans hr) x
  have hfin₂ : (S₂ ∩ (x +ᵥ closedCube d r)).Finite :=
    hfin₁.subset (Set.inter_subset_inter_left _ hsub)
  refine ⟨hfin₂, ?_⟩
  have hsplit : S₁ ∩ (x +ᵥ closedCube d r) =
      ((S₁ \ S₂) ∩ (x +ᵥ closedCube d r)) ∪ (S₂ ∩ (x +ᵥ closedCube d r)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hy₁, hyC⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨⟨hy₁, _⟩, hyC⟩ ↦ ⟨hy₁, hyC⟩)
      (fun ⟨hy₂, hyC⟩ ↦ ⟨hsub hy₂, hyC⟩)⟩
    by_cases hy₂ : y ∈ S₂
    · exact Or.inr ⟨hy₂, hyC⟩
    · exact Or.inl ⟨⟨hy₁, hy₂⟩, hyC⟩
  have hdisj : Disjoint ((S₁ \ S₂) ∩ (x +ᵥ closedCube d r)) (S₂ ∩ (x +ᵥ closedCube d r)) :=
    Set.disjoint_left.mpr fun _ ⟨⟨_, hy₂⟩, _⟩ ⟨hy₂', _⟩ ↦ hy₂ hy₂'
  have hcard : (S₁ ∩ (x +ᵥ closedCube d r)).ncard =
      ((S₁ \ S₂) ∩ (x +ᵥ closedCube d r)).ncard + (S₂ ∩ (x +ᵥ closedCube d r)).ncard := by
    rw [hsplit, Set.ncard_union_eq hdisj hfin_d hfin₂]
  have hcast : ((S₂ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - D =
      (((S₁ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - D) -
        (((S₁ \ S₂) ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d := by
    have hc : ((S₁ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) =
        ((S₁ \ S₂) ∩ (x +ᵥ closedCube d r)).ncard + (S₂ ∩ (x +ᵥ closedCube d r)).ncard := by
      exact_mod_cast hcard
    rw [hc, add_div]; ring
  rw [hcast]
  have htri : |(((S₁ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - D) -
      (((S₁ \ S₂) ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d| ≤
      |((S₁ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - D| +
        |(((S₁ \ S₂) ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - 0| := by
    simpa [sub_zero] using abs_sub _ _
  linarith

private lemma hasUniformDensity_union_of_disjoint_zero {d : ℕ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hdisj : Disjoint S₁ S₂) (h₁ : HasUniformDensity S₁ 0) (h₂ : HasUniformDensity S₂ D) :
    HasUniformDensity (S₁ ∪ S₂) D := by
  intro ε hε
  obtain ⟨R₁, hR₁, hbound₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂, hbound₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, lt_max_iff.mpr (Or.inl hR₁), fun r hr x ↦ ?_⟩
  obtain ⟨hfin₁, hb₁⟩ := hbound₁ r ((le_max_left R₁ R₂).trans hr) x
  obtain ⟨hfin₂, hb₂⟩ := hbound₂ r ((le_max_right R₁ R₂).trans hr) x
  have hunion : (S₁ ∪ S₂) ∩ (x +ᵥ closedCube d r) =
      (S₁ ∩ (x +ᵥ closedCube d r)) ∪ (S₂ ∩ (x +ᵥ closedCube d r)) :=
    Set.union_inter_distrib_right _ _ _
  rw [hunion]
  refine ⟨hfin₁.union hfin₂, ?_⟩
  have hdisjC : Disjoint (S₁ ∩ (x +ᵥ closedCube d r)) (S₂ ∩ (x +ᵥ closedCube d r)) :=
    hdisj.mono Set.inter_subset_left Set.inter_subset_left
  have hcard : (((S₁ ∩ (x +ᵥ closedCube d r)) ∪ (S₂ ∩ (x +ᵥ closedCube d r))).ncard : ℝ) =
      (S₁ ∩ (x +ᵥ closedCube d r)).ncard + (S₂ ∩ (x +ᵥ closedCube d r)).ncard := by
    exact_mod_cast Set.ncard_union_eq hdisjC hfin₁ hfin₂
  rw [hcard, add_div]
  have htri : |((S₁ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d +
      ((S₂ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - D| ≤
      |((S₁ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - 0| +
        |((S₂ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) / r ^ d - D| := by
    rw [add_sub_assoc]
    simpa [sub_zero] using abs_add_le _ _
  linarith

private lemma hasUniformDensity_zero_thickSetA (α β γ : ℝ) :
    HasUniformDensity (thickSetA α β γ) 0 := by
  have horth : IsOrthogonalExpSet (closedCenteredCube 3) (thickSetA α β γ) :=
    (isOrthogonalExpSet_thickLambda α β γ).mono Set.subset_union_left
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3)
    | 0 => WithLp.toLp 2 ![0, β, γ]
    | 1 => WithLp.toLp 2 ![α, 0, γ]
    | 2 => WithLp.toLp 2 ![α, β, 0]
  let dirIdx : Fin 3 → Fin 3
    | 0 => 1
    | 1 => 2
    | 2 => 0
  let S : Fin 3 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := fun i ↦
    AffineSubspace.mk' (p i) (ℝ ∙ EuclideanSpace.single (dirIdx i) (1 : ℝ))
  have hcov : IsCoveredByFiniteAffineSubspacesOfDim 3 1 (thickSetA α β γ) := by
    refine isCoveredByFiniteAffineSubspacesOfDim_iff.mpr ⟨Fin 3, inferInstance, S, fun i ↦ ?_, ?_⟩
    · refine ⟨⟨p i, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩
      dsimp only [S]
      rw [AffineSubspace.direction_mk']
      have hne : EuclideanSpace.single (dirIdx i) (1 : ℝ) ≠ 0 := by
        intro h0
        have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x (dirIdx i)) h0
        simp at h
      rw [finrank_span_singleton hne]
    · intro x hx
      obtain ⟨k, _, rfl | rfl | rfl⟩ := mem_thickSetA_iff.mp hx
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        dsimp only [S]
        rw [SetLike.mem_coe, AffineSubspace.mem_mk']
        have hdiff : WithLp.toLp 2 ![0, β - k, γ] -ᵥ p 0 =
            (-k : ℝ) • EuclideanSpace.single (dirIdx 0) (1 : ℝ) := by
          ext j; fin_cases j <;> simp [p, dirIdx, vsub_eq_sub]
        rw [hdiff]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        dsimp only [S]
        rw [SetLike.mem_coe, AffineSubspace.mem_mk']
        have hdiff : WithLp.toLp 2 ![α, 0, γ - k] -ᵥ p 1 =
            (-k : ℝ) • EuclideanSpace.single (dirIdx 1) (1 : ℝ) := by
          ext j; fin_cases j <;> simp [p, dirIdx, vsub_eq_sub]
        rw [hdiff]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
        dsimp only [S]
        rw [SetLike.mem_coe, AffineSubspace.mem_mk']
        have hdiff : WithLp.toLp 2 ![α - k, β, 0] -ᵥ p 2 =
            (-k : ℝ) • EuclideanSpace.single (dirIdx 2) (1 : ℝ) := by
          ext j; fin_cases j <;> simp [p, dirIdx, vsub_eq_sub]
        rw [hdiff]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact hasUniformDensity_zero_of_isCoveredByFiniteAffineSubspacesOfDim
    (k := 1) (d := 3) (by decide) horth hcov

private lemma hasUniformDensity_zero_zLattice_sdiff_thickSetB :
    HasUniformDensity (Set.range (zLatticeVec (d := 3)) \ thickSetB) 0 := by
  have horth : IsOrthogonalExpSet (closedCenteredCube 3)
      (Set.range (zLatticeVec (d := 3)) \ thickSetB) :=
    (isSpectrumExpSet_closedCenteredCube_range_zLatticeVec 3).isOrthogonalExpSet.mono
      Set.sdiff_subset
  let coordMap : Fin 3 → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := fun j ↦
    { toFun := fun x ↦ x j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let S : Fin 3 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := fun j ↦
    (LinearMap.ker (coordMap j)).toAffineSubspace
  have hcov : IsCoveredByFiniteAffineSubspacesOfDim 3 2
      (Set.range (zLatticeVec (d := 3)) \ thickSetB) := by
    refine isCoveredByFiniteAffineSubspacesOfDim_iff.mpr ⟨Fin 3, inferInstance, S, fun j ↦ ?_, ?_⟩
    · refine ⟨⟨0, by simp [S]⟩, ?_⟩
      dsimp only [S]
      rw [Submodule.toAffineSubspace_direction]
      have hrange : LinearMap.range (coordMap j) = ⊤ := by
        rw [eq_top_iff]
        intro r _
        refine ⟨r • EuclideanSpace.single j (1 : ℝ), ?_⟩
        change r * (EuclideanSpace.single j (1 : ℝ)) j = r
        simp
      have hrk := LinearMap.finrank_range_add_finrank_ker (coordMap j)
      rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrk
      omega
    · rintro y ⟨⟨k, rfl⟩, hyB⟩
      have h0 : ∃ j : Fin 3, k j = 0 := by
        by_contra hall
        push Not at hall
        exact hyB (mem_thickSetB_iff.mpr fun j ↦ ⟨k j, hall j, zLatticeVec_apply k j⟩)
      obtain ⟨j, hj⟩ := h0
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      change zLatticeVec k ∈ LinearMap.ker (coordMap j)
      rw [LinearMap.mem_ker]
      change (zLatticeVec k) j = 0
      rw [zLatticeVec_apply, hj, Int.cast_zero]
  exact hasUniformDensity_zero_of_isCoveredByFiniteAffineSubspacesOfDim
    (k := 2) (d := 3) (by decide) horth hcov

/-- When $\alpha, \beta, \gamma \notin \mathbb{Z}$, $\Lambda = A \cup B$ has uniform density $1$. -/
theorem hasUniformDensity_one_thickLambda {α β γ : ℝ}
    (hα : ∀ k : ℤ, α ≠ k) (hβ : ∀ k : ℤ, β ≠ k) (hγ : ∀ k : ℤ, γ ≠ k) :
    HasUniformDensity (thickLambda α β γ) 1 := by
  have hB_sub : thickSetB ⊆ Set.range (zLatticeVec (d := 3)) := by
    intro x hx
    have hcoord := mem_thickSetB_iff.mp hx
    choose k hk using hcoord
    exact ⟨k, PiLp.ext fun i ↦ (hk i).2.symm⟩
  have hB : HasUniformDensity thickSetB 1 :=
    hasUniformDensity_of_subset_sdiff_zero hB_sub (hasUniformDensity_range_zLatticeVec 3)
      hasUniformDensity_zero_zLattice_sdiff_thickSetB
  rw [thickLambda_def]
  exact hasUniformDensity_union_of_disjoint_zero (disjoint_thickSetA_thickSetB hα hβ hγ)
    (hasUniformDensity_zero_thickSetA α β γ) hB

/-- There exists a maximal orthogonal exponential set for the closed centered unit cube
$Q = [-\frac{1}{2}, \frac{1}{2}]^3$ in $\mathbb{R}^3$ that is not a spectrum of $Q$. -/
theorem exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_finThree :
    ∃ Λ : Set (EuclideanSpace ℝ (Fin 3)),
      IsMaximalOrthogonalExpSet (closedCenteredCube 3) Λ ∧
        ¬ IsSpectrumExpSet (closedCenteredCube 3) Λ := by
  have hhalf : ∀ k : ℤ, (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk ↦ by
    have h12 : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  exact ⟨thickLambda (1 / 2) (1 / 2) (1 / 2),
    isMaximalOrthogonalExpSet_thickLambda hhalf hhalf hhalf,
    not_isSpectrumExpSet_thickLambda hhalf hhalf hhalf⟩

end UniformDensityAndMain

end MeasureTheory

end Papers.arxiv_2410_12387

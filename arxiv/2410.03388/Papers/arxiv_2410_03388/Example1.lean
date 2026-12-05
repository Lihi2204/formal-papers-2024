module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Tetenov, Dmitry Drozdov, "On the
   intersection of fractal cubes", arXiv:2410.03388, https://arxiv.org/abs/2410.03388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03388.IntersectionGraph

/-!
# Example 1: Intersection of Two Order-6 Fractal Squares (Section 3.2)

This module formalizes Example 1 of Tetenov and Drozdov (`arXiv:2410.03388`, `230823.tex:488-522`),
constructing the two order-$6$ fractal squares $K_1, K_2 \subseteq \mathbb{R}^2$ whose reduced
structure graph $\Gamma_\Sigma$ has four vertices $F_0, F_{(-1,0)}, F_{(0,-1)}, F_{(-1,-1)}$ and
four edges, yielding $\#F_{(-1,-1)} = 1$, $\#F_{(-1,0)} = \#F_{(0,-1)} = 2$, and $\#F_0 = 24$.

It also records the Case 1 clarification on `230823.tex:514`: $G_{0,(-1,0)} =
\{(2,1),(4,1),(3,2),(2,3),(4,3),(3,4)\}$ and $G_{0,(0,-1)} =
\{(1,2),(1,4),(2,3),(3,2),(3,4),(4,3)\}$ (the printed text swaps the two edge-digit labels,
leaving $\#G_{0,(-1,0)} = \#G_{0,(0,-1)} = 6$ and $\#F_0 = 24$ intact).
-/

open Set Metric

namespace Papers.arxiv_2410_03388

public section

/-- Canonical 2D integer lattice vector `(a, b) : Fin 2 → ℤ` for Example 1. -/
def ex1Pt (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then a else b

private lemma ex1Pt_eq_iff {a b c d : ℤ} : ex1Pt a b = ex1Pt c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa [ex1Pt] using congr_fun h 0, by simpa [ex1Pt] using congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma eq_ex1Pt (v : Fin 2 → ℤ) : v = ex1Pt (v 0) (v 1) := by
  ext i; fin_cases i <;> rfl

private lemma eq_ex1Pt_iff {d : Fin 2 → ℤ} {a b : ℤ} :
    d = ex1Pt a b ↔ (d 0, d 1) = (a, b) := by
  rw [Prod.mk.injEq, ← ex1Pt_eq_iff, ← eq_ex1Pt d]

/-- Digit set $D_1$ of Example 1 (`230823.tex:498`). -/
def ex1D1 : Finset (Fin 2 → ℤ) :=
  {ex1Pt 0 0, ex1Pt 2 0, ex1Pt 4 0, ex1Pt 2 1, ex1Pt 4 1, ex1Pt 0 2, ex1Pt 1 2, ex1Pt 3 2,
   ex1Pt 2 3, ex1Pt 4 3, ex1Pt 0 4, ex1Pt 1 4, ex1Pt 3 4}

/-- Digit set $D_2$ of Example 1 (`230823.tex:500`). -/
def ex1D2 : Finset (Fin 2 → ℤ) :=
  {ex1Pt 1 1, ex1Pt 2 2, ex1Pt 3 3, ex1Pt 4 4, ex1Pt 5 5, ex1Pt 3 1, ex1Pt 5 1, ex1Pt 4 2,
   ex1Pt 1 3, ex1Pt 5 3, ex1Pt 2 4, ex1Pt 1 5, ex1Pt 3 5}

private def ex1L1 : List (ℤ × ℤ) :=
  [(0, 0), (2, 0), (4, 0), (2, 1), (4, 1), (0, 2), (1, 2), (3, 2),
   (2, 3), (4, 3), (0, 4), (1, 4), (3, 4)]

private def ex1L2 : List (ℤ × ℤ) :=
  [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (3, 1), (5, 1), (4, 2),
   (1, 3), (5, 3), (2, 4), (1, 5), (3, 5)]

private lemma mem_ex1D1_iff {d : Fin 2 → ℤ} : d ∈ ex1D1 ↔ (d 0, d 1) ∈ ex1L1 := by
  rw [show d ∈ ex1D1 ↔ ex1Pt (d 0) (d 1) ∈ ex1D1 by rw [← eq_ex1Pt d]]
  simp only [ex1D1, ex1L1, Finset.mem_insert, Finset.mem_singleton, ex1Pt_eq_iff, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]

private lemma mem_ex1D2_iff {d : Fin 2 → ℤ} : d ∈ ex1D2 ↔ (d 0, d 1) ∈ ex1L2 := by
  rw [show d ∈ ex1D2 ↔ ex1Pt (d 0) (d 1) ∈ ex1D2 by rw [← eq_ex1Pt d]]
  simp only [ex1D2, ex1L2, Finset.mem_insert, Finset.mem_singleton, ex1Pt_eq_iff, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]

private lemma ex1D1_isDigitSet : IsDigitSet 6 ex1D1 := by
  rw [isDigitSet_iff]
  intro d hd i
  rw [mem_ex1D1_iff] at hd
  have hall : ex1L1.all (fun p ↦ decide ((0 ≤ p.1 ∧ p.1 < 6) ∧ (0 ≤ p.2 ∧ p.2 < 6))) = true := by
    decide
  have hb : (0 ≤ d 0 ∧ d 0 < 6) ∧ (0 ≤ d 1 ∧ d 1 < 6) :=
    of_decide_eq_true (List.all_eq_true.mp hall (d 0, d 1) hd)
  fin_cases i <;> [exact hb.1; exact hb.2]

private lemma ex1D2_isDigitSet : IsDigitSet 6 ex1D2 := by
  rw [isDigitSet_iff]
  intro d hd i
  rw [mem_ex1D2_iff] at hd
  have hall : ex1L2.all (fun p ↦ decide ((0 ≤ p.1 ∧ p.1 < 6) ∧ (0 ≤ p.2 ∧ p.2 < 6))) = true := by
    decide
  have hb : (0 ≤ d 0 ∧ d 0 < 6) ∧ (0 ≤ d 1 ∧ d 1 < 6) :=
    of_decide_eq_true (List.all_eq_true.mp hall (d 0, d 1) hd)
  fin_cases i <;> [exact hb.1; exact hb.2]

/-- Public `FaceCode 2` constructor for Example 1 (`(-1, 0)`, `(0, -1)`, `(-1, -1)`). -/
def faceCode2OfPair (a b : ℤ) (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    FaceCode 2 :=
  ⟨fun i ↦ if i = 0 then a else b, fun i ↦ by fin_cases i <;> simpa⟩

private lemma faceCode2OfPair_val {a b : ℤ} {ha : a = -1 ∨ a = 0 ∨ a = 1}
    {hb : b = -1 ∨ b = 0 ∨ b = 1} :
    (faceCode2OfPair a b ha hb).val 0 = a ∧ (faceCode2OfPair a b ha hb).val 1 = b :=
  ⟨rfl, rfl⟩

/-- Face code `(-1, 0)` in Example 1. -/
def ex1FcM10 : FaceCode 2 := faceCode2OfPair (-1) 0 (Or.inl rfl) (Or.inr (Or.inl rfl))

/-- Face code `(0, -1)` in Example 1. -/
def ex1Fc0M1 : FaceCode 2 := faceCode2OfPair 0 (-1) (Or.inr (Or.inl rfl)) (Or.inl rfl)

/-- Face code `(-1, -1)` in Example 1. -/
def ex1FcM1M1 : FaceCode 2 := faceCode2OfPair (-1) (-1) (Or.inl rfl) (Or.inl rfl)

private def fc00 : FaceCode 2 := faceCode2OfPair 0 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
private def fc10 : FaceCode 2 := faceCode2OfPair 1 0 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
private def fc01 : FaceCode 2 := faceCode2OfPair 0 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
private def fc11 : FaceCode 2 := faceCode2OfPair 1 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
private def fc1M1 : FaceCode 2 := faceCode2OfPair 1 (-1) (Or.inr (Or.inr rfl)) (Or.inl rfl)
private def fcM11 : FaceCode 2 := faceCode2OfPair (-1) 1 (Or.inl rfl) (Or.inr (Or.inr rfl))

private lemma faceCode2_ext_pair {α : FaceCode 2} {a b : ℤ} {ha : a = -1 ∨ a = 0 ∨ a = 1}
    {hb : b = -1 ∨ b = 0 ∨ b = 1} (h0 : α.val 0 = a) (h1 : α.val 1 = b) :
    α = faceCode2OfPair a b ha hb := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma faceCode2_cases (α : FaceCode 2) :
    α = fc00 ∨ α = ex1FcM10 ∨ α = ex1Fc0M1 ∨ α = fc10 ∨ α = fc01 ∨
      α = ex1FcM1M1 ∨ α = fc11 ∨ α = fc1M1 ∨ α = fcM11 := by
  rcases α.prop 0 with h0 | h0 | h0 <;> rcases α.prop 1 with h1 | h1 | h1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (faceCode2_ext_pair h0 h1))))))
  · exact Or.inr (Or.inl (faceCode2_ext_pair h0 h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (faceCode2_ext_pair h0 h1))))))))
  · exact Or.inr (Or.inr (Or.inl (faceCode2_ext_pair h0 h1)))
  · exact Or.inl (faceCode2_ext_pair h0 h1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (faceCode2_ext_pair h0 h1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (faceCode2_ext_pair h0 h1))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (faceCode2_ext_pair h0 h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (faceCode2_ext_pair h0 h1)))))))

private lemma mem_ex1_edge_iff {a0 a1 b0 b1 : ℤ} {L : List (ℤ × ℤ)}
    (hL : ex1L1.filter (fun p ↦ decide ((p.1 - 6 * a0 + b0, p.2 - 6 * a1 + b1) ∈ ex1L2)) = L)
    {α β : FaceCode 2} (ha0 : α.val 0 = a0) (ha1 : α.val 1 = a1)
    (hb0 : β.val 0 = b0) (hb1 : β.val 1 = b1) {d : Fin 2 → ℤ} :
    d ∈ edgeDigit 6 ex1D1 ex1D2 α β ↔ (d 0, d 1) ∈ L := by
  rw [mem_edgeDigit_iff, mem_ex1D1_iff, mem_ex1D2_iff, ← hL, List.mem_filter]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha0, ha1, hb0, hb1,
    Nat.cast_ofNat, decide_eq_true_eq]

private lemma interDigit_ex1_eq_singleton :
    interDigit 6 ex1D1 ex1D2 ex1FcM1M1 = {ex1Pt 0 0} := by
  ext d
  rw [interDigit_def, mem_ex1_edge_iff (a0 := -1) (a1 := -1) (b0 := -1) (b1 := -1)
    (L := [(0, 0)]) (by decide) rfl rfl rfl rfl]
  simp only [Finset.mem_singleton, List.mem_singleton, eq_ex1Pt_iff]

private lemma ex1_G_empty {α : FaceCode 2} (hα : α ≠ ex1FcM1M1) :
    interDigit 6 ex1D1 ex1D2 α = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  rw [interDigit_def] at hd
  rcases faceCode2_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mem_ex1_edge_iff (a0 := 0) (a1 := 0) (b0 := 0) (b1 := 0) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_ex1_edge_iff (a0 := -1) (a1 := 0) (b0 := -1) (b1 := 0) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_ex1_edge_iff (a0 := 0) (a1 := -1) (b0 := 0) (b1 := -1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_ex1_edge_iff (a0 := 1) (a1 := 0) (b0 := 1) (b1 := 0) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_ex1_edge_iff (a0 := 0) (a1 := 1) (b0 := 0) (b1 := 1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · exact hα rfl
  · rw [mem_ex1_edge_iff (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_ex1_edge_iff (a0 := 1) (a1 := -1) (b0 := 1) (b1 := -1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_ex1_edge_iff (a0 := -1) (a1 := 1) (b0 := -1) (b1 := 1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd

private lemma ex1_edge_M10_M1M1 :
    edgeDigit 6 ex1D1 ex1D2 ex1FcM10 ex1FcM1M1 = {ex1Pt 0 2, ex1Pt 0 4} := by
  ext d
  rw [mem_ex1_edge_iff (a0 := -1) (a1 := 0) (b0 := -1) (b1 := -1)
    (L := [(0, 2), (0, 4)]) (by decide) rfl rfl rfl rfl]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
    eq_ex1Pt_iff]

private lemma ex1_edge_0M1_M1M1 :
    edgeDigit 6 ex1D1 ex1D2 ex1Fc0M1 ex1FcM1M1 = {ex1Pt 2 0, ex1Pt 4 0} := by
  ext d
  rw [mem_ex1_edge_iff (a0 := 0) (a1 := -1) (b0 := -1) (b1 := -1)
    (L := [(2, 0), (4, 0)]) (by decide) rfl rfl rfl rfl]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
    eq_ex1Pt_iff]

private lemma ex1_edge_00_M1M1 :
    edgeDigit 6 ex1D1 ex1D2 fc00 ex1FcM1M1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  rw [mem_ex1_edge_iff (a0 := 0) (a1 := 0) (b0 := -1) (b1 := -1) (L := [])
    (by decide) rfl rfl rfl rfl] at hd
  simp at hd

/-- Exact edge digit set $G_{0,(-1,0)}$ for Example 1 (`230823.tex:514` swaps the labels of
$G_{0,(-1,0)}$ and $G_{0,(0,-1)}$). -/
theorem ex1_edge_00_M10 :
    edgeDigit 6 ex1D1 ex1D2 0 ex1FcM10 =
      {ex1Pt 2 1, ex1Pt 4 1, ex1Pt 3 2, ex1Pt 2 3, ex1Pt 4 3, ex1Pt 3 4} := by
  ext d
  rw [mem_ex1_edge_iff (a0 := 0) (a1 := 0) (b0 := -1) (b1 := 0)
    (L := [(2, 1), (4, 1), (3, 2), (2, 3), (4, 3), (3, 4)]) (by decide) rfl rfl rfl rfl]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
    eq_ex1Pt_iff]

/-- Exact edge digit set $G_{0,(0,-1)}$ for Example 1 (`230823.tex:514` swaps the labels of
$G_{0,(-1,0)}$ and $G_{0,(0,-1)}$). -/
theorem ex1_edge_00_0M1 :
    edgeDigit 6 ex1D1 ex1D2 0 ex1Fc0M1 =
      {ex1Pt 1 2, ex1Pt 1 4, ex1Pt 2 3, ex1Pt 3 2, ex1Pt 3 4, ex1Pt 4 3} := by
  ext d
  rw [mem_ex1_edge_iff (a0 := 0) (a1 := 0) (b0 := 0) (b1 := -1)
    (L := [(1, 2), (3, 2), (2, 3), (4, 3), (1, 4), (3, 4)]) (by decide) rfl rfl rfl rfl]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
    eq_ex1Pt_iff]
  tauto

private lemma ex1_F_max_empty :
    interSet 6 ex1D1 ex1D2 fc11 = ∅ ∧ interSet 6 ex1D1 ex1D2 fc1M1 = ∅ ∧
      interSet 6 ex1D1 ex1D2 fcM11 = ∅ := by
  have hempty : ∀ α : FaceCode 2, faceIdx α = ∅ → α ≠ ex1FcM1M1 →
      interSet 6 ex1D1 ex1D2 α = ∅ := by
    intro α hJ hne
    rw [interSet_eq_biUnion_structOp (by omega) ex1D1_isDigitSet ex1D2_isDigitSet α]
    rw [iUnion_eq_empty]
    intro β
    rw [iUnion_eq_empty]
    intro hle
    have hβ : β = α := (FaceCode.isMax_iff_faceIdx_empty α).mpr hJ β hle
    subst hβ
    rw [structOp_apply, ← interDigit_def, ex1_G_empty hne]
    simp
  have hne11 : fc11 ≠ ex1FcM1M1 := fun h ↦ by
    have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fc11, ex1FcM1M1, faceCode2OfPair] at this
  have hne1M1 : fc1M1 ≠ ex1FcM1M1 := fun h ↦ by
    have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fc1M1, ex1FcM1M1, faceCode2OfPair] at this
  have hneM11 : fcM11 ≠ ex1FcM1M1 := fun h ↦ by
    have := congr_arg (fun c : FaceCode 2 ↦ c.val 1) h
    norm_num [fcM11, ex1FcM1M1, faceCode2OfPair] at this
  refine ⟨hempty fc11 (by ext i; fin_cases i <;> simp [fc11, faceCode2OfPair]) hne11,
    hempty fc1M1 (by ext i; fin_cases i <;> simp [fc1M1, faceCode2OfPair]) hne1M1,
    hempty fcM11 (by ext i; fin_cases i <;> simp [fcM11, faceCode2OfPair]) hneM11⟩

private lemma ex1_F_10_01_empty :
    interSet 6 ex1D1 ex1D2 fc10 = ∅ ∧ interSet 6 ex1D1 ex1D2 fc01 = ∅ := by
  obtain ⟨h11, h1M1, hM11⟩ := ex1_F_max_empty
  have hne10 : fc10 ≠ ex1FcM1M1 := fun h ↦ by
    have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fc10, ex1FcM1M1, faceCode2OfPair] at this
  have hne01 : fc01 ≠ ex1FcM1M1 := fun h ↦ by
    have := congr_arg (fun c : FaceCode 2 ↦ c.val 1) h
    norm_num [fc01, ex1FcM1M1, faceCode2OfPair] at this
  refine ⟨?_, ?_⟩
  · rw [interSet_eq_biUnion_structOp (by omega) ex1D1_isDigitSet ex1D2_isDigitSet fc10]
    rw [iUnion_eq_empty]
    intro β
    rw [iUnion_eq_empty]
    intro hle
    rcases eq_or_ne fc10 β with rfl | hne
    · rw [structOp_apply, ← interDigit_def, ex1_G_empty hne10]
      simp
    · have h0 : β.val 0 = 1 :=
        (FaceCode.le_iff.mp hle 0 (by simp [fc10, faceCode2OfPair])).symm
      rcases β.prop 1 with h1 | h1 | h1
      · have hβ : β = fc1M1 := faceCode2_ext_pair h0 h1
        rw [hβ, h1M1]; simp
      · exact absurd (faceCode2_ext_pair (ha := Or.inr (Or.inr rfl))
          (hb := Or.inr (Or.inl rfl)) h0 h1).symm hne
      · have hβ : β = fc11 := faceCode2_ext_pair h0 h1
        rw [hβ, h11]; simp
  · rw [interSet_eq_biUnion_structOp (by omega) ex1D1_isDigitSet ex1D2_isDigitSet fc01]
    rw [iUnion_eq_empty]
    intro β
    rw [iUnion_eq_empty]
    intro hle
    rcases eq_or_ne fc01 β with rfl | hne
    · rw [structOp_apply, ← interDigit_def, ex1_G_empty hne01]
      simp
    · have h1 : β.val 1 = 1 :=
        (FaceCode.le_iff.mp hle 1 (by simp [fc01, faceCode2OfPair])).symm
      rcases β.prop 0 with h0 | h0 | h0
      · have hβ : β = fcM11 := faceCode2_ext_pair h0 h1
        rw [hβ, hM11]; simp
      · exact absurd (faceCode2_ext_pair (ha := Or.inr (Or.inl rfl))
          (hb := Or.inr (Or.inr rfl)) h0 h1).symm hne
      · have hβ : β = fc11 := faceCode2_ext_pair h0 h1
        rw [hβ, h11]; simp

private lemma ex1_F_M1M1 : interSet 6 ex1D1 ex1D2 ex1FcM1M1 = {0} := by
  have hsub : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interSet 6 ex1D1 ex1D2 ex1FcM1M1 := by
    have hp : ex1Pt 0 0 ∈ interDigit 6 ex1D1 ex1D2 ex1FcM1M1 := by
      rw [interDigit_ex1_eq_singleton]; exact Finset.mem_singleton_self _
    have hfix := fixedPoint_interDigit_mem_interSet (by omega) ex1D1_isDigitSet
      ex1D2_isDigitSet hp
    have h0 : (((6 : ℕ) : ℝ) - 1)⁻¹ • toEuc (ex1Pt 0 0) = 0 := by
      ext i; fin_cases i <;> simp [ex1Pt]
    rwa [h0] at hfix
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hsub)
  intro x hx
  have hmem := (mem_interSet_iff.mp hx).1
  have hxF1 := (mem_interSet_iff.mp hx).2
  have hxP1 := fractalCube_subset_unitCube (by omega) ex1D1_isDigitSet hmem
  have hxP2 := fractalCube_subset_unitCube (by omega) ex1D2_isDigitSet hxF1
  have hface : x ∈ unitCube 2 ∩ ((· + ex1FcM1M1.toVec) '' unitCube 2) :=
    ⟨hxP1, x - ex1FcM1M1.toVec, hxP2, sub_add_cancel x _⟩
  rw [unitCube_inter_add_eq_faceCube] at hface
  have hJ : faceIdx ex1FcM1M1 = ∅ := by
    ext i; fin_cases i <;> simp [ex1FcM1M1, faceCode2OfPair]
  rw [faceCube_eq_singleton_of_faceIdx_empty hJ, mem_singleton_iff] at hface
  rw [hface]
  ext i
  fin_cases i <;> simp [faceCenter_apply, ex1FcM1M1, faceCode2OfPair] <;> norm_num

private lemma ex1_F_M10 :
    interSet 6 ex1D1 ex1D2 ex1FcM10 = {digitSim 6 (ex1Pt 0 2) 0, digitSim 6 (ex1Pt 0 4) 0} := by
  have hM11 := ex1_F_max_empty.2.2
  have hneM10 : ex1FcM10 ≠ ex1FcM1M1 := fun h ↦ by
    have := congr_arg (fun c : FaceCode 2 ↦ c.val 1) h
    norm_num [ex1FcM10, ex1FcM1M1, faceCode2OfPair] at this
  rw [interSet_eq_biUnion_structOp (by omega) ex1D1_isDigitSet ex1D2_isDigitSet ex1FcM10]
  ext x
  simp only [mem_iUnion, exists_prop, structOp_apply, mem_image, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨β, hle, g, hg, y, hy, rfl⟩
    rcases eq_or_ne ex1FcM10 β with rfl | hne
    · rw [← interDigit_def, ex1_G_empty hneM10] at hg
      exact absurd hg (Finset.notMem_empty _)
    · have h0 : β.val 0 = -1 :=
        (FaceCode.le_iff.mp hle 0 (by simp [ex1FcM10, faceCode2OfPair])).symm
      rcases β.prop 1 with h1 | h1 | h1
      · have hβ : β = ex1FcM1M1 := faceCode2_ext_pair h0 h1
        subst hβ
        rw [ex1_F_M1M1, mem_singleton_iff] at hy
        subst hy
        rw [ex1_edge_M10_M1M1, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl <;> simp
      · exact absurd (faceCode2_ext_pair (ha := Or.inl rfl)
          (hb := Or.inr (Or.inl rfl)) h0 h1).symm hne
      · have hβ : β = fcM11 := faceCode2_ext_pair h0 h1
        rw [hβ, hM11] at hy
        exact absurd hy (notMem_empty _)
  · rintro (rfl | rfl)
    · refine ⟨ex1FcM1M1, by rw [FaceCode.le_iff]; intro i hi; fin_cases i <;>
        simp_all [ex1FcM10, ex1FcM1M1, faceCode2OfPair], ex1Pt 0 2,
        by rw [ex1_edge_M10_M1M1]; simp, 0, by rw [ex1_F_M1M1]; simp, rfl⟩
    · refine ⟨ex1FcM1M1, by rw [FaceCode.le_iff]; intro i hi; fin_cases i <;>
        simp_all [ex1FcM10, ex1FcM1M1, faceCode2OfPair], ex1Pt 0 4,
        by rw [ex1_edge_M10_M1M1]; simp, 0, by rw [ex1_F_M1M1]; simp, rfl⟩

private lemma ex1_F_0M1 :
    interSet 6 ex1D1 ex1D2 ex1Fc0M1 = {digitSim 6 (ex1Pt 2 0) 0, digitSim 6 (ex1Pt 4 0) 0} := by
  have h1M1 := ex1_F_max_empty.2.1
  have hne0M1 : ex1Fc0M1 ≠ ex1FcM1M1 := fun h ↦ by
    have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [ex1Fc0M1, ex1FcM1M1, faceCode2OfPair] at this
  rw [interSet_eq_biUnion_structOp (by omega) ex1D1_isDigitSet ex1D2_isDigitSet ex1Fc0M1]
  ext x
  simp only [mem_iUnion, exists_prop, structOp_apply, mem_image, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨β, hle, g, hg, y, hy, rfl⟩
    rcases eq_or_ne ex1Fc0M1 β with rfl | hne
    · rw [← interDigit_def, ex1_G_empty hne0M1] at hg
      exact absurd hg (Finset.notMem_empty _)
    · have h1 : β.val 1 = -1 :=
        (FaceCode.le_iff.mp hle 1 (by simp [ex1Fc0M1, faceCode2OfPair])).symm
      rcases β.prop 0 with h0 | h0 | h0
      · have hβ : β = ex1FcM1M1 := faceCode2_ext_pair h0 h1
        subst hβ
        rw [ex1_F_M1M1, mem_singleton_iff] at hy
        subst hy
        rw [ex1_edge_0M1_M1M1, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl <;> simp
      · exact absurd (faceCode2_ext_pair (ha := Or.inr (Or.inl rfl))
          (hb := Or.inl rfl) h0 h1).symm hne
      · have hβ : β = fc1M1 := faceCode2_ext_pair h0 h1
        rw [hβ, h1M1] at hy
        exact absurd hy (notMem_empty _)
  · rintro (rfl | rfl)
    · refine ⟨ex1FcM1M1, by rw [FaceCode.le_iff]; intro i hi; fin_cases i <;>
        simp_all [ex1Fc0M1, ex1FcM1M1, faceCode2OfPair], ex1Pt 2 0,
        by rw [ex1_edge_0M1_M1M1]; simp, 0, by rw [ex1_F_M1M1]; simp, rfl⟩
    · refine ⟨ex1FcM1M1, by rw [FaceCode.le_iff]; intro i hi; fin_cases i <;>
        simp_all [ex1Fc0M1, ex1FcM1M1, faceCode2OfPair], ex1Pt 4 0,
        by rw [ex1_edge_0M1_M1M1]; simp, 0, by rw [ex1_F_M1M1]; simp, rfl⟩

/-- Example 1 (`230823.tex:488-522`): The intersection $F_0 = K_1 \cap K_2$ of the two order-$6$
fractal squares in Example 1 has exact cardinality $24$, with $\#F_{(-1,0)} = \#F_{(0,-1)} = 2$
and $\#F_{(-1,-1)} = 1$. -/
theorem example1_intersection_ncard :
    (interSet 6 ex1D1 ex1D2 0).ncard = 24 ∧
      (interSet 6 ex1D1 ex1D2 ex1FcM10).ncard = 2 ∧
      (interSet 6 ex1D1 ex1D2 ex1Fc0M1).ncard = 2 ∧
      (interSet 6 ex1D1 ex1D2 ex1FcM1M1).ncard = 1 := by
  have hM10_ne :
      digitSim 6 (ex1Pt 0 2) (0 : EuclideanSpace ℝ (Fin 2)) ≠ digitSim 6 (ex1Pt 0 4) 0 := by
    intro h
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [digitSim_apply, ex1Pt] at h1
  have h0M1_ne :
      digitSim 6 (ex1Pt 2 0) (0 : EuclideanSpace ℝ (Fin 2)) ≠ digitSim 6 (ex1Pt 4 0) 0 := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [digitSim_apply, ex1Pt] at h0
  have hnc_M10 : (interSet 6 ex1D1 ex1D2 ex1FcM10).ncard = 2 := by
    rw [ex1_F_M10, ncard_pair hM10_ne]
  have hnc_0M1 : (interSet 6 ex1D1 ex1D2 ex1Fc0M1).ncard = 2 := by
    rw [ex1_F_0M1, ncard_pair h0M1_ne]
  have hnc_M1M1 : (interSet 6 ex1D1 ex1D2 ex1FcM1M1).ncard = 1 := by
    rw [ex1_F_M1M1, ncard_singleton]
  have h0_eq : (0 : FaceCode 2) = fc00 := by
    ext i; fin_cases i <;> simp [fc00, faceCode2OfPair]
  have hne00 : fc00 ≠ ex1FcM1M1 := fun h ↦ by
    have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fc00, ex1FcM1M1, faceCode2OfPair] at this
  have hF0_eq : interSet 6 ex1D1 ex1D2 0 =
      structOp 6 ex1D1 ex1D2 0 ex1FcM10 (interSet 6 ex1D1 ex1D2 ex1FcM10) ∪
        structOp 6 ex1D1 ex1D2 0 ex1Fc0M1 (interSet 6 ex1D1 ex1D2 ex1Fc0M1) := by
    rw [interSet_eq_biUnion_structOp (by omega) ex1D1_isDigitSet ex1D2_isDigitSet 0]
    obtain ⟨h11, h1M1, hM11⟩ := ex1_F_max_empty
    obtain ⟨h10, h01⟩ := ex1_F_10_01_empty
    ext x
    simp only [mem_iUnion, exists_prop, mem_union]
    constructor
    · rintro ⟨β, _, hx⟩
      rcases faceCode2_cases β with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h0_eq, structOp_apply, ← interDigit_def, ex1_G_empty hne00] at hx
        simp at hx
      · exact Or.inl hx
      · exact Or.inr hx
      · rw [h10] at hx; simp at hx
      · rw [h01] at hx; simp at hx
      · rw [h0_eq, structOp_apply, ex1_edge_00_M1M1] at hx; simp at hx
      · rw [h11] at hx; simp at hx
      · rw [h1M1] at hx; simp at hx
      · rw [hM11] at hx; simp at hx
    · rintro (hx | hx)
      · exact ⟨ex1FcM10, FaceCode.zero_le ex1FcM10, hx⟩
      · exact ⟨ex1Fc0M1, FaceCode.zero_le ex1Fc0M1, hx⟩
  let fA : ((Fin 2 → ℤ) × EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ digitSim 6 p.1 p.2
  let SA : Finset ((Fin 2 → ℤ) × EuclideanSpace ℝ (Fin 2)) :=
    (edgeDigit 6 ex1D1 ex1D2 0 ex1FcM10) ×ˢ
      ({digitSim 6 (ex1Pt 0 2) 0, digitSim 6 (ex1Pt 0 4) 0} : Finset _)
  let SB : Finset ((Fin 2 → ℤ) × EuclideanSpace ℝ (Fin 2)) :=
    (edgeDigit 6 ex1D1 ex1D2 0 ex1Fc0M1) ×ˢ
      ({digitSim 6 (ex1Pt 2 0) 0, digitSim 6 (ex1Pt 4 0) 0} : Finset _)
  have hSA_card : SA.card = 12 := by
    rw [Finset.card_product, ex1_edge_00_M10, Finset.card_pair hM10_ne]
    decide
  have hSB_card : SB.card = 12 := by
    rw [Finset.card_product, ex1_edge_00_0M1, Finset.card_pair h0M1_ne]
    decide
  have hfA_inj : Set.InjOn fA (SA : Set _) := by
    rintro ⟨g₁, y₁⟩ h1 ⟨g₂, y₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hcoord0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    have hcoord1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    have hy1_0 : y₁ 0 = 0 := by rcases h1.2 with rfl | rfl <;> simp [digitSim_apply, ex1Pt]
    have hy2_0 : y₂ 0 = 0 := by rcases h2.2 with rfl | rfl <;> simp [digitSim_apply, ex1Pt]
    have hg0 : g₁ 0 = g₂ 0 := by
      simp only [fA, digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul]
        at hcoord0
      rw [hy1_0, hy2_0, zero_add, zero_add] at hcoord0
      norm_num at hcoord0
      exact Int.cast_injective hcoord0
    have hcases : y₁ = y₂ ∧ g₁ 1 = g₂ 1 := by
      simp only [fA, digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul]
        at hcoord1
      rcases h1.2 with rfl | rfl <;> rcases h2.2 with rfl | rfl
      · refine ⟨rfl, ?_⟩
        simp only [digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, ex1Pt, Fin.isValue,
          one_ne_zero, ↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul] at hcoord1
        norm_num at hcoord1
        exact Int.cast_injective hcoord1
      · exfalso
        simp only [digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, ex1Pt, Fin.isValue,
          one_ne_zero, ↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul] at hcoord1
        have h6 : (6 : ℝ) * (g₁ 1 - g₂ 1 : ℤ) = 2 := by push_cast; linarith
        have hdiv : (6 : ℤ) * (g₁ 1 - g₂ 1) = 2 := by exact_mod_cast h6
        omega
      · exfalso
        simp only [digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, ex1Pt, Fin.isValue,
          one_ne_zero, ↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul] at hcoord1
        have h6 : (6 : ℝ) * (g₁ 1 - g₂ 1 : ℤ) = -2 := by push_cast; linarith
        have hdiv : (6 : ℤ) * (g₁ 1 - g₂ 1) = -2 := by exact_mod_cast h6
        omega
      · refine ⟨rfl, ?_⟩
        simp only [digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, ex1Pt, Fin.isValue,
          one_ne_zero, ↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul] at hcoord1
        norm_num at hcoord1
        exact Int.cast_injective hcoord1
    ext i
    · fin_cases i <;> [exact hg0; exact hcases.2]
    · exact hcases.1 ▸ rfl
  have hfB_inj : Set.InjOn fA (SB : Set _) := by
    rintro ⟨g₁, y₁⟩ h1 ⟨g₂, y₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hcoord0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    have hcoord1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    have hy1_1 : y₁ 1 = 0 := by rcases h1.2 with rfl | rfl <;> simp [digitSim_apply, ex1Pt]
    have hy2_1 : y₂ 1 = 0 := by rcases h2.2 with rfl | rfl <;> simp [digitSim_apply, ex1Pt]
    have hg1 : g₁ 1 = g₂ 1 := by
      simp only [fA, digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul]
        at hcoord1
      rw [hy1_1, hy2_1, zero_add, zero_add] at hcoord1
      norm_num at hcoord1
      exact Int.cast_injective hcoord1
    have hcases : y₁ = y₂ ∧ g₁ 0 = g₂ 0 := by
      simp only [fA, digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul]
        at hcoord0
      rcases h1.2 with rfl | rfl <;> rcases h2.2 with rfl | rfl
      · refine ⟨rfl, ?_⟩
        simp only [digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, ex1Pt, Fin.isValue,
          ↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul] at hcoord0
        norm_num at hcoord0
        exact Int.cast_injective hcoord0
      · exfalso
        simp only [digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, ex1Pt, Fin.isValue,
          ↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul] at hcoord0
        have h6 : (6 : ℝ) * (g₁ 0 - g₂ 0 : ℤ) = 2 := by push_cast; linarith
        have hdiv : (6 : ℤ) * (g₁ 0 - g₂ 0) = 2 := by exact_mod_cast h6
        omega
      · exfalso
        simp only [digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, ex1Pt, Fin.isValue,
          ↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul] at hcoord0
        have h6 : (6 : ℝ) * (g₁ 0 - g₂ 0 : ℤ) = -2 := by push_cast; linarith
        have hdiv : (6 : ℤ) * (g₁ 0 - g₂ 0) = -2 := by exact_mod_cast h6
        omega
      · refine ⟨rfl, ?_⟩
        simp only [digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, ex1Pt, Fin.isValue,
          ↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul] at hcoord0
        norm_num at hcoord0
        exact Int.cast_injective hcoord0
    ext i
    · fin_cases i <;> [exact hcases.2; exact hg1]
    · exact hcases.1 ▸ rfl
  have hdisj : Disjoint (SA.image fA) (SB.image fA) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨⟨g₁, y₁⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨⟨g₂, y₂⟩, h2, heq⟩
    rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hcoord0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp only [fA, digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul]
      at hcoord0
    have hy1_0 : y₁ 0 = 0 := by rcases h1.2 with rfl | rfl <;> simp [digitSim_apply, ex1Pt]
    rw [hy1_0, zero_add] at hcoord0
    rcases h2.2 with rfl | rfl <;>
      simp only [digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, ex1Pt, Fin.isValue,
        ↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul] at hcoord0
    · have h6 : (6 : ℝ) * (g₁ 0 - g₂ 0 : ℤ) = 2 := by push_cast; linarith
      have : (6 : ℤ) * (g₁ 0 - g₂ 0) = 2 := by exact_mod_cast h6
      omega
    · have h6 : (6 : ℝ) * (g₁ 0 - g₂ 0 : ℤ) = 4 := by push_cast; linarith
      have : (6 : ℤ) * (g₁ 0 - g₂ 0) = 4 := by exact_mod_cast h6
      omega
  have hF0_fin : interSet 6 ex1D1 ex1D2 0 = ((SA.image fA ∪ SB.image fA : Finset _) : Set _) := by
    rw [hF0_eq]
    ext x
    simp only [Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, structOp_apply, mem_iUnion,
      exists_prop, ex1_F_M10, ex1_F_0M1, mem_insert_iff, mem_singleton_iff, fA, SA, SB]
    constructor
    · rintro (⟨g, hg, y, hy, rfl⟩ | ⟨g, hg, y, hy, rfl⟩)
      · exact Or.inl ⟨(g, y), ⟨hg, hy⟩, rfl⟩
      · exact Or.inr ⟨(g, y), ⟨hg, hy⟩, rfl⟩
    · rintro (⟨⟨g, y⟩, ⟨hg, hy⟩, rfl⟩ | ⟨⟨g, y⟩, ⟨hg, hy⟩, rfl⟩)
      · exact Or.inl ⟨g, hg, y, hy, rfl⟩
      · exact Or.inr ⟨g, hg, y, hy, rfl⟩
  have hnc_F0 : (interSet 6 ex1D1 ex1D2 0).ncard = 24 := by
    rw [hF0_fin, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hfA_inj, Finset.card_image_of_injOn hfB_inj, hSA_card, hSB_card]
  exact ⟨hnc_F0, hnc_M10, hnc_0M1, hnc_M1M1⟩

end

end Papers.arxiv_2410_03388

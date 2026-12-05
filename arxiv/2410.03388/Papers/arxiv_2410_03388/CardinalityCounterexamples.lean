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

public import Papers.arxiv_2410_03388.Cardinality

/-!
# Counterexamples for Theorem 12.1 and Theorem 12.2 (Section 3.4)

This module formalizes the two explicit Case 1 counterexamples to literal statements in
Theorem 12 (`230823.tex:670-674`) of Tetenov and Drozdov (`arXiv:2410.03388`):
1. `thm12_1_shortcut_counterexample`: for $k=2$, $n=4$, $D_1 = \{0,2\}^2$, and
   $D_2 = \{(1,0), (1,1), (3,1), (3,3)\}$, $\Gamma_0$ is the chain $0 \prec (-1,0) \prec (-1,-1)$
   with $\#G_{0,(-1,0)} = \#G_{(-1,0),(-1,-1)} = 1$, $G_0 = G_{(-1,0)} = \emptyset$, and
   $\#G_{(-1,-1)} = 1$, yet the shortcut edge $G_{0,(-1,-1)} = \{(2,2)\}$ yields
   $F_0 = \{(1/2, 1/8), (1/2, 1/2)\}$ (`ncard = 2 ≠ 1`).
2. `thm12_2_eq_counterexample`: for $k=2$, $n=3$, $D_1 = \{(1,0), (0,1), (0,2), (2,0)\}$, and
   $D_2 = \{(0,0), (2,2)\}$, the graph $\Gamma_0$ consists of $0 \to (-1,0)$ and $0 \to (0,-1)$
   with total edge-product sum $2$, yet both branches collide at $(1/3, 1/3)$ giving
   $\#F_0 = 1 \ne 2$.
-/

open Set Metric

namespace Papers.arxiv_2410_03388

public section

private def pt2 (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then a else b

private lemma pt2_eq_iff {a b c d : ℤ} : pt2 a b = pt2 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa [pt2] using congr_fun h 0, by simpa [pt2] using congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma eq_pt2 (v : Fin 2 → ℤ) : v = pt2 (v 0) (v 1) := by
  ext i; fin_cases i <;> rfl

private lemma eq_pt2_iff {d : Fin 2 → ℤ} {a b : ℤ} : d = pt2 a b ↔ (d 0, d 1) = (a, b) := by
  rw [Prod.mk.injEq, ← pt2_eq_iff, ← eq_pt2 d]

private def fc2 (a b : ℤ) (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    FaceCode 2 :=
  ⟨fun i ↦ if i = 0 then a else b, fun i ↦ by fin_cases i <;> simpa⟩

private lemma fc2_ext {α : FaceCode 2} {a b : ℤ} {ha : a = -1 ∨ a = 0 ∨ a = 1}
    {hb : b = -1 ∨ b = 0 ∨ b = 1} (h0 : α.val 0 = a) (h1 : α.val 1 = b) :
    α = fc2 a b ha hb := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private def fc00_2 : FaceCode 2 := fc2 0 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
private def fcM10_2 : FaceCode 2 := fc2 (-1) 0 (Or.inl rfl) (Or.inr (Or.inl rfl))
private def fc0M1_2 : FaceCode 2 := fc2 0 (-1) (Or.inr (Or.inl rfl)) (Or.inl rfl)
private def fc10_2 : FaceCode 2 := fc2 1 0 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
private def fc01_2 : FaceCode 2 := fc2 0 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
private def fcM1M1_2 : FaceCode 2 := fc2 (-1) (-1) (Or.inl rfl) (Or.inl rfl)
private def fc11_2 : FaceCode 2 := fc2 1 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
private def fc1M1_2 : FaceCode 2 := fc2 1 (-1) (Or.inr (Or.inr rfl)) (Or.inl rfl)
private def fcM11_2 : FaceCode 2 := fc2 (-1) 1 (Or.inl rfl) (Or.inr (Or.inr rfl))

private lemma fc2_cases (α : FaceCode 2) :
    α = fc00_2 ∨ α = fcM10_2 ∨ α = fc0M1_2 ∨ α = fc10_2 ∨ α = fc01_2 ∨
      α = fcM1M1_2 ∨ α = fc11_2 ∨ α = fc1M1_2 ∨ α = fcM11_2 := by
  rcases α.prop 0 with h0 | h0 | h0 <;> rcases α.prop 1 with h1 | h1 | h1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fc2_ext h0 h1))))))
  · exact Or.inr (Or.inl (fc2_ext h0 h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fc2_ext h0 h1))))))))
  · exact Or.inr (Or.inr (Or.inl (fc2_ext h0 h1)))
  · exact Or.inl (fc2_ext h0 h1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fc2_ext h0 h1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fc2_ext h0 h1))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (fc2_ext h0 h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fc2_ext h0 h1)))))))

/-! ### Theorem 12.1 Counterexample (Shortcut Edge $0 \to (-1,-1)$) -/

private def t12c1L1 : List (ℤ × ℤ) := [(0, 0), (0, 2), (2, 0), (2, 2)]
private def t12c1L2 : List (ℤ × ℤ) := [(1, 0), (1, 1), (3, 1), (3, 3)]

private def t12c1D1 : Finset (Fin 2 → ℤ) := {pt2 0 0, pt2 0 2, pt2 2 0, pt2 2 2}
private def t12c1D2 : Finset (Fin 2 → ℤ) := {pt2 1 0, pt2 1 1, pt2 3 1, pt2 3 3}

private lemma mem_t12c1D1_iff {d : Fin 2 → ℤ} : d ∈ t12c1D1 ↔ (d 0, d 1) ∈ t12c1L1 := by
  rw [show d ∈ t12c1D1 ↔ pt2 (d 0) (d 1) ∈ t12c1D1 by rw [← eq_pt2 d]]
  simp only [t12c1D1, t12c1L1, Finset.mem_insert, Finset.mem_singleton, pt2_eq_iff, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]

private lemma mem_t12c1D2_iff {d : Fin 2 → ℤ} : d ∈ t12c1D2 ↔ (d 0, d 1) ∈ t12c1L2 := by
  rw [show d ∈ t12c1D2 ↔ pt2 (d 0) (d 1) ∈ t12c1D2 by rw [← eq_pt2 d]]
  simp only [t12c1D2, t12c1L2, Finset.mem_insert, Finset.mem_singleton, pt2_eq_iff, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]

private lemma t12c1D1_isDigitSet : IsDigitSet 4 t12c1D1 := by
  rw [isDigitSet_iff]
  intro d hd i
  rw [mem_t12c1D1_iff] at hd
  have hall : t12c1L1.all (fun p ↦ decide ((0 ≤ p.1 ∧ p.1 < 4) ∧ (0 ≤ p.2 ∧ p.2 < 4))) = true :=
    by decide
  have hb := of_decide_eq_true (List.all_eq_true.mp hall (d 0, d 1) hd)
  fin_cases i <;> [exact hb.1; exact hb.2]

private lemma t12c1D2_isDigitSet : IsDigitSet 4 t12c1D2 := by
  rw [isDigitSet_iff]
  intro d hd i
  rw [mem_t12c1D2_iff] at hd
  have hall : t12c1L2.all (fun p ↦ decide ((0 ≤ p.1 ∧ p.1 < 4) ∧ (0 ≤ p.2 ∧ p.2 < 4))) = true :=
    by decide
  have hb := of_decide_eq_true (List.all_eq_true.mp hall (d 0, d 1) hd)
  fin_cases i <;> [exact hb.1; exact hb.2]

private lemma mem_t12c1_edge_iff {a0 a1 b0 b1 : ℤ} {L : List (ℤ × ℤ)}
    (hL : t12c1L1.filter (fun p ↦ decide ((p.1 - 4 * a0 + b0, p.2 - 4 * a1 + b1) ∈ t12c1L2)) = L)
    {α β : FaceCode 2} (ha0 : α.val 0 = a0) (ha1 : α.val 1 = a1)
    (hb0 : β.val 0 = b0) (hb1 : β.val 1 = b1) {d : Fin 2 → ℤ} :
    d ∈ edgeDigit 4 t12c1D1 t12c1D2 α β ↔ (d 0, d 1) ∈ L := by
  rw [mem_edgeDigit_iff, mem_t12c1D1_iff, mem_t12c1D2_iff, ← hL, List.mem_filter]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha0, ha1, hb0, hb1,
    Nat.cast_ofNat, decide_eq_true_eq]

private lemma t12c1_G_eq_empty {α : FaceCode 2} (hα : α ≠ fcM1M1_2) :
    interDigit 4 t12c1D1 t12c1D2 α = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  rw [interDigit_def] at hd
  rcases fc2_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mem_t12c1_edge_iff (a0 := 0) (a1 := 0) (b0 := 0) (b1 := 0) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_t12c1_edge_iff (a0 := -1) (a1 := 0) (b0 := -1) (b1 := 0) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_t12c1_edge_iff (a0 := 0) (a1 := -1) (b0 := 0) (b1 := -1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_t12c1_edge_iff (a0 := 1) (a1 := 0) (b0 := 1) (b1 := 0) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_t12c1_edge_iff (a0 := 0) (a1 := 1) (b0 := 0) (b1 := 1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · exact hα rfl
  · rw [mem_t12c1_edge_iff (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_t12c1_edge_iff (a0 := 1) (a1 := -1) (b0 := 1) (b1 := -1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  · rw [mem_t12c1_edge_iff (a0 := -1) (a1 := 1) (b0 := -1) (b1 := 1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd

private lemma t12c1_G_M1M1 : interDigit 4 t12c1D1 t12c1D2 fcM1M1_2 = {pt2 0 0} := by
  ext d
  rw [interDigit_def, mem_t12c1_edge_iff (a0 := -1) (a1 := -1) (b0 := -1) (b1 := -1)
    (L := [(0, 0)]) (by decide) rfl rfl rfl rfl]
  simp only [Finset.mem_singleton, List.mem_singleton, eq_pt2_iff]

private lemma t12c1_F_max_empty :
    interSet 4 t12c1D1 t12c1D2 fc11_2 = ∅ ∧
    interSet 4 t12c1D1 t12c1D2 fc1M1_2 = ∅ ∧
    interSet 4 t12c1D1 t12c1D2 fcM11_2 = ∅ := by
  have hempty : ∀ α : FaceCode 2, faceIdx α = ∅ → α ≠ fcM1M1_2 →
      interSet 4 t12c1D1 t12c1D2 α = ∅ := by
    intro α hJ hne
    rw [interSet_eq_biUnion_structOp (by omega) t12c1D1_isDigitSet t12c1D2_isDigitSet α]
    rw [iUnion_eq_empty]
    intro β
    rw [iUnion_eq_empty]
    intro hle
    have hβ : β = α := (FaceCode.isMax_iff_faceIdx_empty α).mpr hJ β hle
    subst hβ
    rw [structOp_apply, ← interDigit_def, t12c1_G_eq_empty hne]
    simp
  have h1 : fc11_2 ≠ fcM1M1_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fc11_2, fcM1M1_2, fc2] at this
  have h2 : fc1M1_2 ≠ fcM1M1_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fc1M1_2, fcM1M1_2, fc2] at this
  have h3 : fcM11_2 ≠ fcM1M1_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 1) h
    norm_num [fcM11_2, fcM1M1_2, fc2] at this
  refine ⟨hempty fc11_2 (by ext i; fin_cases i <;> simp [fc11_2, fc2]) h1,
    hempty fc1M1_2 (by ext i; fin_cases i <;> simp [fc1M1_2, fc2]) h2,
    hempty fcM11_2 (by ext i; fin_cases i <;> simp [fcM11_2, fc2]) h3⟩

private lemma t12c1_F_M1M1 : interSet 4 t12c1D1 t12c1D2 fcM1M1_2 = {0} := by
  have hmax : ¬ ∃ β, structReach 4 t12c1D1 t12c1D2 fcM1M1_2 β := by
    rintro ⟨β, h⟩
    have hst := structReach_strict_le h
    have hJ : faceIdx fcM1M1_2 = ∅ := by ext i; fin_cases i <;> simp [fcM1M1_2, fc2]
    exact hst.2 ((FaceCode.isMax_iff_faceIdx_empty fcM1M1_2).mpr hJ β hst.1).symm
  rw [interSet_eq_fractalCube_of_maximal (by omega) t12c1D1_isDigitSet t12c1D2_isDigitSet hmax,
    t12c1_G_M1M1, fractalCube_singleton (by omega)]
  have h0 : (((4 : ℕ) : ℝ) - 1)⁻¹ • toEuc (pt2 0 0) = 0 := by
    ext i; fin_cases i <;> simp [pt2]
  rw [h0]

private lemma t12c1_F_empty_others :
    interSet 4 t12c1D1 t12c1D2 fc0M1_2 = ∅ ∧
    interSet 4 t12c1D1 t12c1D2 fc10_2 = ∅ ∧
    interSet 4 t12c1D1 t12c1D2 fc01_2 = ∅ := by
  obtain ⟨h11, h1M1, hM11⟩ := t12c1_F_max_empty
  have hne0M1 : fc0M1_2 ≠ fcM1M1_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fc0M1_2, fcM1M1_2, fc2] at this
  have hne10 : fc10_2 ≠ fcM1M1_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fc10_2, fcM1M1_2, fc2] at this
  have hne01 : fc01_2 ≠ fcM1M1_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 1) h
    norm_num [fc01_2, fcM1M1_2, fc2] at this
  have he0M1 : edgeDigit 4 t12c1D1 t12c1D2 fc0M1_2 fcM1M1_2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_t12c1_edge_iff (a0 := 0) (a1 := -1) (b0 := -1) (b1 := -1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  refine ⟨?_, ?_, ?_⟩
  · rw [interSet_eq_biUnion_structOp (by omega) t12c1D1_isDigitSet t12c1D2_isDigitSet fc0M1_2,
      iUnion_eq_empty]
    intro β
    rw [iUnion_eq_empty]
    intro hle
    rcases eq_or_ne fc0M1_2 β with rfl | hne
    · rw [structOp_apply, ← interDigit_def, t12c1_G_eq_empty hne0M1]; simp
    · have h1 : β.val 1 = -1 := (FaceCode.le_iff.mp hle 1 (by simp [fc0M1_2, fc2])).symm
      rcases β.prop 0 with h0 | h0 | h0
      · have hβ : β = fcM1M1_2 := fc2_ext h0 h1
        rw [hβ, structOp_apply, he0M1]; simp
      · exact absurd (fc2_ext (ha := Or.inr (Or.inl rfl)) (hb := Or.inl rfl) h0 h1).symm hne
      · have hβ : β = fc1M1_2 := fc2_ext h0 h1
        rw [hβ, h1M1]; simp
  · rw [interSet_eq_biUnion_structOp (by omega) t12c1D1_isDigitSet t12c1D2_isDigitSet fc10_2,
      iUnion_eq_empty]
    intro β
    rw [iUnion_eq_empty]
    intro hle
    rcases eq_or_ne fc10_2 β with rfl | hne
    · rw [structOp_apply, ← interDigit_def, t12c1_G_eq_empty hne10]; simp
    · have h0 : β.val 0 = 1 := (FaceCode.le_iff.mp hle 0 (by simp [fc10_2, fc2])).symm
      rcases β.prop 1 with h1 | h1 | h1
      · have hβ : β = fc1M1_2 := fc2_ext h0 h1
        rw [hβ, h1M1]; simp
      · exact absurd
          (fc2_ext (ha := Or.inr (Or.inr rfl)) (hb := Or.inr (Or.inl rfl)) h0 h1).symm hne
      · have hβ : β = fc11_2 := fc2_ext h0 h1
        rw [hβ, h11]; simp
  · rw [interSet_eq_biUnion_structOp (by omega) t12c1D1_isDigitSet t12c1D2_isDigitSet fc01_2,
      iUnion_eq_empty]
    intro β
    rw [iUnion_eq_empty]
    intro hle
    rcases eq_or_ne fc01_2 β with rfl | hne
    · rw [structOp_apply, ← interDigit_def, t12c1_G_eq_empty hne01]; simp
    · have h1 : β.val 1 = 1 := (FaceCode.le_iff.mp hle 1 (by simp [fc01_2, fc2])).symm
      rcases β.prop 0 with h0 | h0 | h0
      · have hβ : β = fcM11_2 := fc2_ext h0 h1
        rw [hβ, hM11]; simp
      · exact absurd
          (fc2_ext (ha := Or.inr (Or.inl rfl)) (hb := Or.inr (Or.inr rfl)) h0 h1).symm hne
      · have hβ : β = fc11_2 := fc2_ext h0 h1
        rw [hβ, h11]; simp

/-- Case 1 Counterexample to literal Theorem 12.1 (`230823.tex:671-672`): for $k=2$, $n=4$,
$D_1 = \{0, 2\}^2$, $D_2 = \{(1,0), (1,1), (3,1), (3,3)\}$, the reachable subgraph $\Gamma_0$
is the chain $0 \prec (-1,0) \prec (-1,-1)$ with $\#G_{0,(-1,0)} = \#G_{(-1,0),(-1,-1)} = 1$,
$G_0 = G_{(-1,0)} = \emptyset$, and $\#G_{(-1,-1)} = 1$, yet the shortcut edge
$G_{0,(-1,-1)} = \{(2,2)\}$ yields $F_0 = \{(1/2, 1/8), (1/2, 1/2)\}$ with $\#F_0 = 2 \ne 1$. -/
theorem thm12_1_shortcut_counterexample :
    ∃ (k n : ℕ) (_ : 2 ≤ n) (D₁ D₂ : Finset (Fin k → ℤ))
      (_ : IsDigitSet n D₁) (_ : IsDigitSet n D₂) (α : FaceCode k)
      (p : ℕ) (γ : Fin (p + 1) → FaceCode k),
      γ 0 = α ∧
      (∀ i j : Fin (p + 1), i < j → structReach n D₁ D₂ (γ i) (γ j)) ∧
      (∀ β : FaceCode k, structReachEq n D₁ D₂ α β ↔ ∃ j : Fin (p + 1), β = γ j) ∧
      (∀ j : Fin p, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).card = 1 ∧
        interDigit n D₁ D₂ (γ j.castSucc) = ∅) ∧
      (interDigit n D₁ D₂ (γ (Fin.last p))).card = 1 ∧
      (interSet n D₁ D₂ α).ncard ≠ 1 := by
  let γ : Fin 3 → FaceCode 2 := ![fc00_2, fcM10_2, fcM1M1_2]
  have h0_eq : (0 : FaceCode 2) = fc00_2 := by
    ext i; fin_cases i <;> simp [fc00_2, fc2]
  have he_0_M10 : edgeDigit 4 t12c1D1 t12c1D2 fc00_2 fcM10_2 = {pt2 2 0} := by
    ext d
    rw [mem_t12c1_edge_iff (a0 := 0) (a1 := 0) (b0 := -1) (b1 := 0) (L := [(2, 0)])
      (by decide) rfl rfl rfl rfl]
    simp [eq_pt2_iff]
  have he_M10_M1M1 : edgeDigit 4 t12c1D1 t12c1D2 fcM10_2 fcM1M1_2 = {pt2 0 2} := by
    ext d
    rw [mem_t12c1_edge_iff (a0 := -1) (a1 := 0) (b0 := -1) (b1 := -1) (L := [(0, 2)])
      (by decide) rfl rfl rfl rfl]
    simp [eq_pt2_iff]
  have he_0_M1M1 : edgeDigit 4 t12c1D1 t12c1D2 fc00_2 fcM1M1_2 = {pt2 2 2} := by
    ext d
    rw [mem_t12c1_edge_iff (a0 := 0) (a1 := 0) (b0 := -1) (b1 := -1) (L := [(2, 2)])
      (by decide) rfl rfl rfl rfl]
    simp [eq_pt2_iff]
  have hFM1M1_ne : (interSet 4 t12c1D1 t12c1D2 fcM1M1_2).Nonempty := by
    rw [t12c1_F_M1M1]; exact ⟨0, rfl⟩
  have hneM10 : fcM10_2 ≠ fcM1M1_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 1) h
    norm_num [fcM10_2, fcM1M1_2, fc2] at this
  have hFM10_eq : interSet 4 t12c1D1 t12c1D2 fcM10_2 = {digitSim 4 (pt2 0 2) 0} := by
    obtain ⟨_, _, hM11⟩ := t12c1_F_max_empty
    rw [interSet_eq_biUnion_structOp (by omega) t12c1D1_isDigitSet t12c1D2_isDigitSet fcM10_2]
    ext x
    simp only [mem_iUnion, exists_prop, structOp_apply, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨β, hle, g, hg, y, hy, rfl⟩
      rcases eq_or_ne fcM10_2 β with rfl | hne
      · rw [← interDigit_def, t12c1_G_eq_empty hneM10] at hg
        exact absurd hg (Finset.notMem_empty _)
      · have h0 : β.val 0 = -1 := (FaceCode.le_iff.mp hle 0 (by simp [fcM10_2, fc2])).symm
        rcases β.prop 1 with h1 | h1 | h1
        · have hβ : β = fcM1M1_2 := fc2_ext h0 h1
          rw [hβ] at hg hy
          rw [t12c1_F_M1M1, mem_singleton_iff] at hy; subst hy
          rw [he_M10_M1M1, Finset.mem_singleton] at hg; subst hg; rfl
        · exact absurd (fc2_ext (ha := Or.inl rfl) (hb := Or.inr (Or.inl rfl)) h0 h1).symm hne
        · have hβ : β = fcM11_2 := fc2_ext h0 h1
          rw [hβ, hM11] at hy; exact absurd hy (notMem_empty _)
    · rintro rfl
      refine ⟨fcM1M1_2, by rw [FaceCode.le_iff]; intro i hi; fin_cases i <;>
        simp_all [fcM10_2, fcM1M1_2, fc2], pt2 0 2, by rw [he_M10_M1M1]; simp,
        0, by rw [t12c1_F_M1M1]; rfl, rfl⟩
  have hFM10_ne : (interSet 4 t12c1D1 t12c1D2 fcM10_2).Nonempty := by
    rw [hFM10_eq]; exact ⟨_, rfl⟩
  have h_0_M10 : structReach 4 t12c1D1 t12c1D2 fc00_2 fcM10_2 := by
    refine structReach_single ?_ (structEdge_iff.mpr ⟨?_, ⟨pt2 2 0, ?_⟩, hFM10_ne⟩)
    · intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
      norm_num [fc00_2, fcM10_2, fc2] at this
    · rw [← h0_eq]; exact FaceCode.zero_le _
    · rw [he_0_M10]; simp
  have h_M10_M1M1 : structReach 4 t12c1D1 t12c1D2 fcM10_2 fcM1M1_2 := by
    refine structReach_single hneM10 (structEdge_iff.mpr ⟨?_, ⟨pt2 0 2, ?_⟩, hFM1M1_ne⟩)
    · rw [FaceCode.le_iff]; intro i hi; fin_cases i <;> simp_all [fcM10_2, fcM1M1_2, fc2]
    · rw [he_M10_M1M1]; simp
  have h_0_M1M1 : structReach 4 t12c1D1 t12c1D2 fc00_2 fcM1M1_2 :=
    structReach_trans h_0_M10 h_M10_M1M1
  have hF0_eq : interSet 4 t12c1D1 t12c1D2 0 =
      {digitSim 4 (pt2 2 0) (digitSim 4 (pt2 0 2) 0), digitSim 4 (pt2 2 2) 0} := by
    obtain ⟨h11, h1M1, hM11⟩ := t12c1_F_max_empty
    obtain ⟨h0M1, h10, h01⟩ := t12c1_F_empty_others
    rw [interSet_eq_biUnion_structOp (by omega) t12c1D1_isDigitSet t12c1D2_isDigitSet 0, h0_eq]
    ext x
    simp only [mem_iUnion, exists_prop, structOp_apply, mem_image, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨β, _, g, hg, y, hy, rfl⟩
      rcases fc2_cases β with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← interDigit_def, t12c1_G_eq_empty (by
          intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
          norm_num [fc00_2, fcM1M1_2, fc2] at this)] at hg
        exact absurd hg (Finset.notMem_empty _)
      · rw [hFM10_eq, mem_singleton_iff] at hy; subst hy
        rw [he_0_M10, Finset.mem_singleton] at hg; subst hg; exact Or.inl rfl
      · rw [h0M1] at hy; exact absurd hy (notMem_empty _)
      · rw [h10] at hy; exact absurd hy (notMem_empty _)
      · rw [h01] at hy; exact absurd hy (notMem_empty _)
      · rw [t12c1_F_M1M1, mem_singleton_iff] at hy; subst hy
        rw [he_0_M1M1, Finset.mem_singleton] at hg; subst hg; exact Or.inr rfl
      · rw [h11] at hy; exact absurd hy (notMem_empty _)
      · rw [h1M1] at hy; exact absurd hy (notMem_empty _)
      · rw [hM11] at hy; exact absurd hy (notMem_empty _)
    · rintro (rfl | rfl)
      · refine ⟨fcM10_2, by rw [← h0_eq]; exact FaceCode.zero_le _, pt2 2 0,
          by rw [he_0_M10]; simp, digitSim 4 (pt2 0 2) 0, by rw [hFM10_eq]; rfl, rfl⟩
      · refine ⟨fcM1M1_2, by rw [← h0_eq]; exact FaceCode.zero_le _, pt2 2 2,
          by rw [he_0_M1M1]; simp, 0, by rw [t12c1_F_M1M1]; rfl, rfl⟩
  have hpts_ne : digitSim 4 (pt2 2 0) (digitSim 4 (pt2 0 2) (0 : EuclideanSpace ℝ (Fin 2))) ≠
      digitSim 4 (pt2 2 2) 0 := by
    intro h
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [digitSim_apply, pt2] at h1
  refine ⟨2, 4, by omega, t12c1D1, t12c1D2, t12c1D1_isDigitSet, t12c1D2_isDigitSet,
    0, 2, γ, h0_eq.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact h_0_M10
    · exact h_0_M1M1
    · exact h_M10_M1M1
  · intro β
    constructor
    · intro hreachEq
      have hne : (interSet 4 t12c1D1 t12c1D2 β).Nonempty :=
        structReachEq_nonempty_end (by rw [hF0_eq]; exact ⟨_, Or.inl rfl⟩) hreachEq
      obtain ⟨h11, h1M1, hM11⟩ := t12c1_F_max_empty
      obtain ⟨h0M1, h10, h01⟩ := t12c1_F_empty_others
      rcases fc2_cases β with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · rw [h0M1] at hne; exact absurd hne (not_nonempty_iff_eq_empty.mpr rfl)
      · rw [h10] at hne; exact absurd hne (not_nonempty_iff_eq_empty.mpr rfl)
      · rw [h01] at hne; exact absurd hne (not_nonempty_iff_eq_empty.mpr rfl)
      · exact ⟨2, rfl⟩
      · rw [h11] at hne; exact absurd hne (not_nonempty_iff_eq_empty.mpr rfl)
      · rw [h1M1] at hne; exact absurd hne (not_nonempty_iff_eq_empty.mpr rfl)
      · rw [hM11] at hne; exact absurd hne (not_nonempty_iff_eq_empty.mpr rfl)
    · rintro ⟨j, rfl⟩
      fin_cases j
      · change structReachEq 4 t12c1D1 t12c1D2 0 fc00_2
        rw [h0_eq]; exact structReachEq_refl _ _ _
      · change structReachEq 4 t12c1D1 t12c1D2 0 fcM10_2
        rw [h0_eq]; exact structReachEq_of_reach h_0_M10
      · change structReachEq 4 t12c1D1 t12c1D2 0 fcM1M1_2
        rw [h0_eq]; exact structReachEq_of_reach h_0_M1M1
  · intro j
    fin_cases j
    · refine ⟨by simp [γ, he_0_M10], t12c1_G_eq_empty fun h ↦ ?_⟩
      have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
      norm_num [γ, fc00_2, fcM1M1_2, fc2] at this
    · refine ⟨by simp [γ, he_M10_M1M1], t12c1_G_eq_empty hneM10⟩
  · simp [γ, t12c1_G_M1M1]
  · rw [hF0_eq, Set.ncard_pair hpts_ne]
    decide

/-! ### Theorem 12.2 Counterexample (Branch Collision at $(1/3, 1/3)$) -/

private def t12c2L1 : List (ℤ × ℤ) := [(1, 0), (0, 1), (0, 2), (2, 0)]
private def t12c2L2 : List (ℤ × ℤ) := [(0, 0), (2, 2)]

private def t12c2D1 : Finset (Fin 2 → ℤ) := {pt2 1 0, pt2 0 1, pt2 0 2, pt2 2 0}
private def t12c2D2 : Finset (Fin 2 → ℤ) := {pt2 0 0, pt2 2 2}

private lemma mem_t12c2D1_iff {d : Fin 2 → ℤ} : d ∈ t12c2D1 ↔ (d 0, d 1) ∈ t12c2L1 := by
  rw [show d ∈ t12c2D1 ↔ pt2 (d 0) (d 1) ∈ t12c2D1 by rw [← eq_pt2 d]]
  simp only [t12c2D1, t12c2L1, Finset.mem_insert, Finset.mem_singleton, pt2_eq_iff, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]

private lemma mem_t12c2D2_iff {d : Fin 2 → ℤ} : d ∈ t12c2D2 ↔ (d 0, d 1) ∈ t12c2L2 := by
  rw [show d ∈ t12c2D2 ↔ pt2 (d 0) (d 1) ∈ t12c2D2 by rw [← eq_pt2 d]]
  simp only [t12c2D2, t12c2L2, Finset.mem_insert, Finset.mem_singleton, pt2_eq_iff, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]

private lemma t12c2D1_isDigitSet : IsDigitSet 3 t12c2D1 := by
  rw [isDigitSet_iff]
  intro d hd i
  rw [mem_t12c2D1_iff] at hd
  have hall : t12c2L1.all (fun p ↦ decide ((0 ≤ p.1 ∧ p.1 < 3) ∧ (0 ≤ p.2 ∧ p.2 < 3))) = true :=
    by decide
  have hb := of_decide_eq_true (List.all_eq_true.mp hall (d 0, d 1) hd)
  fin_cases i <;> [exact hb.1; exact hb.2]

private lemma t12c2D2_isDigitSet : IsDigitSet 3 t12c2D2 := by
  rw [isDigitSet_iff]
  intro d hd i
  rw [mem_t12c2D2_iff] at hd
  have hall : t12c2L2.all (fun p ↦ decide ((0 ≤ p.1 ∧ p.1 < 3) ∧ (0 ≤ p.2 ∧ p.2 < 3))) = true :=
    by decide
  have hb := of_decide_eq_true (List.all_eq_true.mp hall (d 0, d 1) hd)
  fin_cases i <;> [exact hb.1; exact hb.2]

private lemma mem_t12c2_edge_iff {a0 a1 b0 b1 : ℤ} {L : List (ℤ × ℤ)}
    (hL : t12c2L1.filter (fun p ↦ decide ((p.1 - 3 * a0 + b0, p.2 - 3 * a1 + b1) ∈ t12c2L2)) = L)
    {α β : FaceCode 2} (ha0 : α.val 0 = a0) (ha1 : α.val 1 = a1)
    (hb0 : β.val 0 = b0) (hb1 : β.val 1 = b1) {d : Fin 2 → ℤ} :
    d ∈ edgeDigit 3 t12c2D1 t12c2D2 α β ↔ (d 0, d 1) ∈ L := by
  rw [mem_edgeDigit_iff, mem_t12c2D1_iff, mem_t12c2D2_iff, ← hL, List.mem_filter]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha0, ha1, hb0, hb1,
    Nat.cast_ofNat, decide_eq_true_eq]

private lemma t12c2_F_max_empty :
    interSet 3 t12c2D1 t12c2D2 fcM1M1_2 = ∅ ∧
    interSet 3 t12c2D1 t12c2D2 fc11_2 = ∅ ∧
    interSet 3 t12c2D1 t12c2D2 fc1M1_2 = ∅ ∧
    interSet 3 t12c2D1 t12c2D2 fcM11_2 = ∅ := by
  have hG_emp : ∀ α : FaceCode 2, faceIdx α = ∅ → interDigit 3 t12c2D1 t12c2D2 α = ∅ := by
    intro α hJ
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [interDigit_def] at hd
    have h0 : α.val 0 ≠ 0 := fun h ↦ Finset.notMem_empty 0 (hJ ▸ mem_faceIdx_iff.mpr h)
    have h1 : α.val 1 ≠ 0 := fun h ↦ Finset.notMem_empty 1 (hJ ▸ mem_faceIdx_iff.mpr h)
    rcases α.prop 0 with ha0 | ha0 | ha0 <;> rcases α.prop 1 with ha1 | ha1 | ha1
    · rw [mem_t12c2_edge_iff (a0 := -1) (a1 := -1) (b0 := -1) (b1 := -1) (L := [])
        (by decide) ha0 ha1 ha0 ha1] at hd; simp at hd
    · exact h1 ha1
    · rw [mem_t12c2_edge_iff (a0 := -1) (a1 := 1) (b0 := -1) (b1 := 1) (L := [])
        (by decide) ha0 ha1 ha0 ha1] at hd; simp at hd
    · exact h0 ha0
    · exact h0 ha0
    · exact h0 ha0
    · rw [mem_t12c2_edge_iff (a0 := 1) (a1 := -1) (b0 := 1) (b1 := -1) (L := [])
        (by decide) ha0 ha1 ha0 ha1] at hd; simp at hd
    · exact h1 ha1
    · rw [mem_t12c2_edge_iff (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1) (L := [])
        (by decide) ha0 ha1 ha0 ha1] at hd; simp at hd
  have hempty : ∀ α : FaceCode 2, faceIdx α = ∅ → interSet 3 t12c2D1 t12c2D2 α = ∅ := by
    intro α hJ
    rw [interSet_eq_biUnion_structOp (by omega) t12c2D1_isDigitSet t12c2D2_isDigitSet α,
      iUnion_eq_empty]
    intro β
    rw [iUnion_eq_empty]
    intro hle
    have hβ : β = α := (FaceCode.isMax_iff_faceIdx_empty α).mpr hJ β hle
    rw [hβ, structOp_apply, ← interDigit_def, hG_emp α hJ]
    simp
  refine ⟨hempty fcM1M1_2 (by ext i; fin_cases i <;> simp [fcM1M1_2, fc2]),
    hempty fc11_2 (by ext i; fin_cases i <;> simp [fc11_2, fc2]),
    hempty fc1M1_2 (by ext i; fin_cases i <;> simp [fc1M1_2, fc2]),
    hempty fcM11_2 (by ext i; fin_cases i <;> simp [fcM11_2, fc2])⟩

/-- Counterexample to the literal cardinality equality of Theorem 12.2 (`230823.tex:674`): for
$k=2$, $n=3$, $D_1 = \{(1,0),(0,1),(0,2),(2,0)\}$, $D_2 = \{(0,0),(2,2)\}$, the graph $\Gamma_0$
consists of $0 \to (-1,0)$ and $0 \to (0,-1)$ (no shortcuts, maximal digit cardinality $1$,
$G_0 = \emptyset$), so the chain-product sum equals $2$, yet both branches collide at $(1/3, 1/3)$
giving $\#F_0 = 1 \ne 2$. -/
theorem thm12_2_eq_counterexample :
    ∃ (k n : ℕ) (_ : 2 ≤ n) (D₁ D₂ : Finset (Fin k → ℤ))
      (_ : IsDigitSet n D₁) (_ : IsDigitSet n D₂) (α : FaceCode k),
      (∀ β : FaceCode k, structReachEq n D₁ D₂ α β → (interSet n D₁ D₂ β).Nonempty →
        ((¬ ∃ γ, structReach n D₁ D₂ β γ) → (interDigit n D₁ D₂ β).card = 1) ∧
        ((∃ γ, structReach n D₁ D₂ β γ) → interDigit n D₁ D₂ β = ∅)) ∧
      (interSet n D₁ D₂ α).ncard ≠
        ∑ c ∈ maxEdgeChains n D₁ D₂ α, chainEdgeProd n D₁ D₂ c := by
  obtain ⟨hM1M1, h11, h1M1, hM11⟩ := t12c2_F_max_empty
  have h0_eq : (0 : FaceCode 2) = fc00_2 := by
    ext i; fin_cases i <;> simp [fc00_2, fc2]
  have hG_0 : interDigit 3 t12c2D1 t12c2D2 fc00_2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [interDigit_def, mem_t12c2_edge_iff (a0 := 0) (a1 := 0) (b0 := 0) (b1 := 0) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  have hG_M10 : interDigit 3 t12c2D1 t12c2D2 fcM10_2 = {pt2 0 2} := by
    ext d
    rw [interDigit_def, mem_t12c2_edge_iff (a0 := -1) (a1 := 0) (b0 := -1) (b1 := 0)
      (L := [(0, 2)]) (by decide) rfl rfl rfl rfl]
    simp [eq_pt2_iff]
  have hG_0M1 : interDigit 3 t12c2D1 t12c2D2 fc0M1_2 = {pt2 2 0} := by
    ext d
    rw [interDigit_def, mem_t12c2_edge_iff (a0 := 0) (a1 := -1) (b0 := 0) (b1 := -1)
      (L := [(2, 0)]) (by decide) rfl rfl rfl rfl]
    simp [eq_pt2_iff]
  have he_0_M10 : edgeDigit 3 t12c2D1 t12c2D2 fc00_2 fcM10_2 = {pt2 1 0} := by
    ext d
    rw [mem_t12c2_edge_iff (a0 := 0) (a1 := 0) (b0 := -1) (b1 := 0) (L := [(1, 0)])
      (by decide) rfl rfl rfl rfl]
    simp [eq_pt2_iff]
  have he_0_0M1 : edgeDigit 3 t12c2D1 t12c2D2 fc00_2 fc0M1_2 = {pt2 0 1} := by
    ext d
    rw [mem_t12c2_edge_iff (a0 := 0) (a1 := 0) (b0 := 0) (b1 := -1) (L := [(0, 1)])
      (by decide) rfl rfl rfl rfl]
    simp [eq_pt2_iff]
  have he_0_10 : edgeDigit 3 t12c2D1 t12c2D2 fc00_2 fc10_2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_t12c2_edge_iff (a0 := 0) (a1 := 0) (b0 := 1) (b1 := 0) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  have he_0_01 : edgeDigit 3 t12c2D1 t12c2D2 fc00_2 fc01_2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_t12c2_edge_iff (a0 := 0) (a1 := 0) (b0 := 0) (b1 := 1) (L := [])
      (by decide) rfl rfl rfl rfl] at hd
    simp at hd
  have hmax_M10 : ¬ ∃ β, structReach 3 t12c2D1 t12c2D2 fcM10_2 β := by
    rintro ⟨β, hβ⟩
    have hst := structReach_strict_le hβ
    have hne_end := structReach_nonempty_end hβ
    have h0 : β.val 0 = -1 := (FaceCode.le_iff.mp hst.1 0 (by simp [fcM10_2, fc2])).symm
    rcases β.prop 1 with h1 | h1 | h1
    · have hβ_eq : β = fcM1M1_2 := fc2_ext h0 h1
      rw [hβ_eq, hM1M1] at hne_end
      exact absurd hne_end (not_nonempty_iff_eq_empty.mpr rfl)
    · exact hst.2 (fc2_ext (ha := Or.inl rfl) (hb := Or.inr (Or.inl rfl)) h0 h1).symm
    · have hβ_eq : β = fcM11_2 := fc2_ext h0 h1
      rw [hβ_eq, hM11] at hne_end
      exact absurd hne_end (not_nonempty_iff_eq_empty.mpr rfl)
  have hmax_0M1 : ¬ ∃ β, structReach 3 t12c2D1 t12c2D2 fc0M1_2 β := by
    rintro ⟨β, hβ⟩
    have hst := structReach_strict_le hβ
    have hne_end := structReach_nonempty_end hβ
    have h1 : β.val 1 = -1 := (FaceCode.le_iff.mp hst.1 1 (by simp [fc0M1_2, fc2])).symm
    rcases β.prop 0 with h0 | h0 | h0
    · have hβ_eq : β = fcM1M1_2 := fc2_ext h0 h1
      rw [hβ_eq, hM1M1] at hne_end
      exact absurd hne_end (not_nonempty_iff_eq_empty.mpr rfl)
    · exact hst.2 (fc2_ext (ha := Or.inr (Or.inl rfl)) (hb := Or.inl rfl) h0 h1).symm
    · have hβ_eq : β = fc1M1_2 := fc2_ext h0 h1
      rw [hβ_eq, h1M1] at hne_end
      exact absurd hne_end (not_nonempty_iff_eq_empty.mpr rfl)
  have hFM10_eq : interSet 3 t12c2D1 t12c2D2 fcM10_2 = {WithLp.toLp 2 ![0, 1]} := by
    rw [interSet_eq_fractalCube_of_maximal (by omega) t12c2D1_isDigitSet t12c2D2_isDigitSet
      hmax_M10, hG_M10, fractalCube_singleton (by omega)]
    congr 1; ext i; fin_cases i
    · simp [pt2]
    · simp [pt2]; norm_num
  have hF0M1_eq : interSet 3 t12c2D1 t12c2D2 fc0M1_2 = {WithLp.toLp 2 ![1, 0]} := by
    rw [interSet_eq_fractalCube_of_maximal (by omega) t12c2D1_isDigitSet t12c2D2_isDigitSet
      hmax_0M1, hG_0M1, fractalCube_singleton (by omega)]
    congr 1; ext i; fin_cases i
    · simp [pt2]; norm_num
    · simp [pt2]
  have hF0_decomp : interSet 3 t12c2D1 t12c2D2 0 =
      structOp 3 t12c2D1 t12c2D2 fc00_2 fcM10_2 (interSet 3 t12c2D1 t12c2D2 fcM10_2) ∪
      structOp 3 t12c2D1 t12c2D2 fc00_2 fc0M1_2 (interSet 3 t12c2D1 t12c2D2 fc0M1_2) := by
    rw [interSet_eq_biUnion_structOp (by omega) t12c2D1_isDigitSet t12c2D2_isDigitSet 0, h0_eq]
    ext x
    simp only [mem_iUnion, exists_prop, mem_union]
    constructor
    · rintro ⟨β, _, hx⟩
      rcases fc2_cases β with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [structOp_apply, ← interDigit_def, hG_0] at hx; simp at hx
      · exact Or.inl hx
      · exact Or.inr hx
      · rw [structOp_apply, he_0_10] at hx; simp at hx
      · rw [structOp_apply, he_0_01] at hx; simp at hx
      · rw [hM1M1, structOp_apply] at hx; simp at hx
      · rw [h11, structOp_apply] at hx; simp at hx
      · rw [h1M1, structOp_apply] at hx; simp at hx
      · rw [hM11, structOp_apply] at hx; simp at hx
    · rintro (hx | hx)
      · exact ⟨fcM10_2, by rw [← h0_eq]; exact FaceCode.zero_le _, hx⟩
      · exact ⟨fc0M1_2, by rw [← h0_eq]; exact FaceCode.zero_le _, hx⟩
  have hF0_eq : interSet 3 t12c2D1 t12c2D2 0 = {WithLp.toLp 2 ![1 / 3, 1 / 3]} := by
    rw [hF0_decomp]
    ext x
    simp only [mem_union, structOp_apply, mem_iUnion, mem_image, exists_prop,
      he_0_M10, he_0_0M1, hFM10_eq, hF0M1_eq, Finset.mem_singleton, mem_singleton_iff]
    constructor
    · rintro (⟨g, rfl, y, rfl, rfl⟩ | ⟨g, rfl, y, rfl, rfl⟩)
      · ext i; fin_cases i <;> simp [digitSim_apply, pt2]
      · ext i; fin_cases i <;> simp [digitSim_apply, pt2]
    · rintro rfl
      refine Or.inl ⟨pt2 1 0, rfl, WithLp.toLp 2 ![0, 1], rfl, ?_⟩
      ext i; fin_cases i <;> simp [digitSim_apply, pt2]
  have hFM10_ne : (interSet 3 t12c2D1 t12c2D2 fcM10_2).Nonempty := by
    rw [hFM10_eq]; exact ⟨_, rfl⟩
  have hF0M1_ne : (interSet 3 t12c2D1 t12c2D2 fc0M1_2).Nonempty := by
    rw [hF0M1_eq]; exact ⟨_, rfl⟩
  have hF0_ne : (interSet 3 t12c2D1 t12c2D2 0).Nonempty := by
    rw [hF0_eq]; exact ⟨_, rfl⟩
  have he0_M10_reach : structEdge 3 t12c2D1 t12c2D2 fc00_2 fcM10_2 :=
    structEdge_iff.mpr ⟨by rw [← h0_eq]; exact FaceCode.zero_le _,
      ⟨pt2 1 0, by rw [he_0_M10]; simp⟩, hFM10_ne⟩
  have he0_0M1_reach : structEdge 3 t12c2D1 t12c2D2 fc00_2 fc0M1_2 :=
    structEdge_iff.mpr ⟨by rw [← h0_eq]; exact FaceCode.zero_le _,
      ⟨pt2 0 1, by rw [he_0_0M1]; simp⟩, hF0M1_ne⟩
  have hne0_M10 : fc00_2 ≠ fcM10_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fc00_2, fcM10_2, fc2] at this
  have hne0_0M1 : fc00_2 ≠ fc0M1_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 1) h
    norm_num [fc00_2, fc0M1_2, fc2] at this
  have hnext_eq : nextStructEdges 3 t12c2D1 t12c2D2 0 = {fcM10_2, fc0M1_2} := by
    ext β
    rw [mem_nextStructEdges_iff, h0_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne_β, hedge⟩
      have hne_end := (structEdge_iff.mp hedge).2.2
      have hge := (structEdge_iff.mp hedge).2.1
      rcases fc2_cases β with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne_β
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [he_0_10] at hge; exact absurd hge (by simp)
      · rw [he_0_01] at hge; exact absurd hge (by simp)
      · rw [hM1M1] at hne_end; exact absurd hne_end (not_nonempty_iff_eq_empty.mpr rfl)
      · rw [h11] at hne_end; exact absurd hne_end (not_nonempty_iff_eq_empty.mpr rfl)
      · rw [h1M1] at hne_end; exact absurd hne_end (not_nonempty_iff_eq_empty.mpr rfl)
      · rw [hM11] at hne_end; exact absurd hne_end (not_nonempty_iff_eq_empty.mpr rfl)
    · rintro (rfl | rfl)
      · exact ⟨hne0_M10, he0_M10_reach⟩
      · exact ⟨hne0_0M1, he0_0M1_reach⟩
  have hM10_ne_0M1 : fcM10_2 ≠ fc0M1_2 := by
    intro h; have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [fcM10_2, fc0M1_2, fc2] at this
  have hsum_eq :
      ∑ c ∈ maxEdgeChains 3 t12c2D1 t12c2D2 0, chainEdgeProd 3 t12c2D1 t12c2D2 c = 2 := by
    rw [sum_chainEdgeProd_maxEdgeChains_step hF0_ne ⟨fcM10_2, by rw [hnext_eq]; simp⟩,
      hnext_eq, Finset.sum_pair hM10_ne_0M1,
      maxEdgeChains_singleton_of_maximal hFM10_ne hmax_M10,
      maxEdgeChains_singleton_of_maximal hF0M1_ne hmax_0M1,
      h0_eq, he_0_M10, he_0_0M1]
    simp
  refine ⟨2, 3, by omega, t12c2D1, t12c2D2, t12c2D1_isDigitSet, t12c2D2_isDigitSet, 0, ?_, ?_⟩
  · intro β hreach hβ_ne
    rcases structReachEq_iff.mp hreach with rfl | hstrict
    · refine ⟨fun hno ↦ False.elim (hno ⟨fcM10_2,
        h0_eq ▸ structReach_single hne0_M10 he0_M10_reach⟩), fun _ ↦ ?_⟩
      rw [h0_eq, hG_0]
    · obtain ⟨p, hp, γ, hγ0, hγlast, hstep⟩ := structReach_exists_chain hstrict
      let j0 : Fin p := ⟨0, hp⟩
      have hj0_mem : γ j0.succ ∈ nextStructEdges 3 t12c2D1 t12c2D2 0 := by
        rw [mem_nextStructEdges_iff, ← hγ0]
        exact hstep j0
      rw [hnext_eq, Finset.mem_insert, Finset.mem_singleton] at hj0_mem
      have hβ_mem : β = fcM10_2 ∨ β = fc0M1_2 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with hp1 | hp2
        · have hlast_eq : j0.succ = Fin.last p := Fin.ext (by simp [j0]; omega)
          rwa [hlast_eq, hγlast] at hj0_mem
        · exfalso
          let j1 : Fin p := ⟨1, hp2⟩
          have hreach1 : structReach 3 t12c2D1 t12c2D2 (γ j0.succ) (γ j1.succ) :=
            structReach_single (hstep j1).1 (hstep j1).2
          rcases hj0_mem with h1 | h1 <;> rw [h1] at hreach1
          · exact hmax_M10 ⟨_, hreach1⟩
          · exact hmax_0M1 ⟨_, hreach1⟩
      rcases hβ_mem with rfl | rfl
      · exact ⟨fun _ ↦ by simp [hG_M10], fun hex ↦ False.elim (hmax_M10 hex)⟩
      · exact ⟨fun _ ↦ by simp [hG_0M1], fun hex ↦ False.elim (hmax_0M1 hex)⟩
  · rw [hF0_eq, Set.ncard_singleton, hsum_eq]
    decide

end

end Papers.arxiv_2410_03388

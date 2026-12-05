module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muwen Wang, Ghulam Haidar, Faisal
   Yousafzai, Murad Ul Islam Khan, Waseem Sikandar, Asad Ul Islam Khan, "Metric dimensions of
   bicyclic graphs with potential applications in Supply Chain Logistics", arXiv:2409.02947
   (v1), https://arxiv.org/abs/2409.02947. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02947.Defs

/-!
# Metric-Basis Resolving Families for Type-III Bicyclic Graphs

This module provides the shared theta-distance utilities and the four general 2-element
resolving-set theorems used across Theorems 1--4 and Section 3 of
Wang--Haidar--Yousafzai--Khan--Sikandar--Khan (`arXiv:2409.02947v1`):

1. `isMetricGenerator_bicyclicTypeIII_familyA`:
   $\{v_1, v_{\lfloor (p+r)/2 \rfloor + 1}\}$ for `1 ≤ r < p` and `r + 3 ≤ q` (`q - r > 2`).
2. `isMetricGenerator_bicyclicTypeIII_familyB1`:
   $\{v_1, v_{p+2}\}$ for `1 ≤ r < p`, `q = r + 2`, and `p ≠ q`.
3. `isMetricGenerator_bicyclicTypeIII_familyB2`:
   $\{v_1, v_{p+2}\}$ for `1 ≤ p = r`, `p + 3 ≤ q`, and `q ≠ p + 4`.
4. `isMetricGenerator_bicyclicTypeIII_familyE`:
   $\{v_1, v_{\lfloor (p+q)/2 \rfloor}\}$ for `1 ≤ r`, `2 ≤ q ≤ r + 1`, `r ≤ p ∨ p = q`,
   and `4 ≤ p + q`.

Helper lemmas `injective_of_theta_parts`, `injective_of_theta_formulas`,
`eq_or_add_eq_of_min_sub_eq`, `eq_of_min_pair_eq`, and `eq_of_min_add_sub_eq` factor the shared
case decomposition and distance-pair injectivity proofs.
-/

public section

namespace Papers.arxiv_2409_02947

open SimpleGraph

/-! ### 1. Shared Distance and Injectivity Utilities -/

/-- Exhaustive case split on `Fin 3` avoiding `fin_cases`. -/
private lemma fin3_cases (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 := by
  simp only [Fin.ext_iff]; omega

/-- Determining `thetaMinArm a` from lower bounds on all three arms and one matching arm, without
unfolding `thetaMinArm` across module boundaries. -/
lemma thetaMinArm_eq_of_arms {a : Fin 3 → ℕ} {m : ℕ}
    (h0 : m ≤ a 0) (h1 : m ≤ a 1) (h2 : m ≤ a 2)
    (hex : a 0 = m ∨ a 1 = m ∨ a 2 = m) : thetaMinArm a = m := by
  refine le_antisymm ?_ ?_
  · rcases hex with h | h | h
    · exact h ▸ thetaMinArm_le a 0
    · exact h ▸ thetaMinArm_le a 1
    · exact h ▸ thetaMinArm_le a 2
  · obtain ⟨e, he⟩ := exists_arm_eq_thetaMinArm a
    rw [← he]
    rcases fin3_cases e with rfl | rfl | rfl <;> assumption

/-- Rewriting `thetaArmDist0` on arm `e` using an explicit arm length `a e = n`. -/
lemma thetaArmDist0_inr_eq {a : Fin 3 → ℕ} {e : Fin 3} {n : ℕ} (ha : a e = n)
    (i : Fin (a e - 1)) :
    thetaArmDist0 a (Sum.inr ⟨e, i⟩) = min (i.1 + 1) (thetaMinArm a + (n - (i.1 + 1))) := by
  rw [thetaArmDist0_inr, congrArg (· - (i.1 + 1)) ha]

/-- Rewriting `thetaArmDist1` on arm `e` using an explicit arm length `a e = n`. -/
lemma thetaArmDist1_inr_eq {a : Fin 3 → ℕ} {e : Fin 3} {n : ℕ} (ha : a e = n)
    (i : Fin (a e - 1)) :
    thetaArmDist1 a (Sum.inr ⟨e, i⟩) = min (n - (i.1 + 1)) (thetaMinArm a + (i.1 + 1)) := by
  rw [thetaArmDist1_inr, congrArg (· - (i.1 + 1)) ha]

/-- Rewriting `Nat.dist` into symmetric difference for linear arithmetic. -/
lemma nat_dist_eq (a b : ℕ) : Nat.dist a b = (a - b) + (b - a) := by
  dsimp [Nat.dist]

/-- Generic injectivity decomposition on the vertex space of a 3-arm theta graph. -/
lemma injective_of_theta_parts {α : Type*} {a : Fin 3 → ℕ}
    (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) → α)
    (hinl : f (Sum.inl 0) ≠ f (Sum.inl 1))
    (h0_0 : ∀ i : Fin (a 0 - 1), f (Sum.inl 0) ≠ f (Sum.inr ⟨0, i⟩))
    (h0_1 : ∀ i : Fin (a 1 - 1), f (Sum.inl 0) ≠ f (Sum.inr ⟨1, i⟩))
    (h0_2 : ∀ i : Fin (a 2 - 1), f (Sum.inl 0) ≠ f (Sum.inr ⟨2, i⟩))
    (h1_0 : ∀ i : Fin (a 0 - 1), f (Sum.inl 1) ≠ f (Sum.inr ⟨0, i⟩))
    (h1_1 : ∀ i : Fin (a 1 - 1), f (Sum.inl 1) ≠ f (Sum.inr ⟨1, i⟩))
    (h1_2 : ∀ i : Fin (a 2 - 1), f (Sum.inl 1) ≠ f (Sum.inr ⟨2, i⟩))
    (hs0 : ∀ i₁ i₂ : Fin (a 0 - 1), f (Sum.inr ⟨0, i₁⟩) = f (Sum.inr ⟨0, i₂⟩) → i₁ = i₂)
    (hs1 : ∀ i₁ i₂ : Fin (a 1 - 1), f (Sum.inr ⟨1, i₁⟩) = f (Sum.inr ⟨1, i₂⟩) → i₁ = i₂)
    (hs2 : ∀ i₁ i₂ : Fin (a 2 - 1), f (Sum.inr ⟨2, i₁⟩) = f (Sum.inr ⟨2, i₂⟩) → i₁ = i₂)
    (h01 : ∀ (i₀ : Fin (a 0 - 1)) (i₁ : Fin (a 1 - 1)),
      f (Sum.inr ⟨0, i₀⟩) ≠ f (Sum.inr ⟨1, i₁⟩))
    (h02 : ∀ (i₀ : Fin (a 0 - 1)) (i₂ : Fin (a 2 - 1)),
      f (Sum.inr ⟨0, i₀⟩) ≠ f (Sum.inr ⟨2, i₂⟩))
    (h12 : ∀ (i₁ : Fin (a 1 - 1)) (i₂ : Fin (a 2 - 1)),
      f (Sum.inr ⟨1, i₁⟩) ≠ f (Sum.inr ⟨2, i₂⟩)) :
    Function.Injective f := by
  have hinl_inr : ∀ (b : Fin 2) (e : Fin 3) (i : Fin (a e - 1)),
      f (Sum.inl b) ≠ f (Sum.inr ⟨e, i⟩) := by
    intro b e i
    rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases fin3_cases e with rfl | rfl | rfl
    · exact h0_0 i
    · exact h0_1 i
    · exact h0_2 i
    · exact h1_0 i
    · exact h1_1 i
    · exact h1_2 i
  intro z₁ z₂ heq
  rcases z₁ with b₁ | ⟨e₁, i₁⟩ <;> rcases z₂ with b₂ | ⟨e₂, i₂⟩
  · rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;>
      rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl
    · rfl
    · exact absurd heq hinl
    · exact absurd heq.symm hinl
    · rfl
  · exact absurd heq (hinl_inr b₁ e₂ i₂)
  · exact absurd heq.symm (hinl_inr b₂ e₁ i₁)
  · rcases fin3_cases e₁ with rfl | rfl | rfl <;>
      rcases fin3_cases e₂ with rfl | rfl | rfl
    · exact congrArg (Sum.inr ∘ Sigma.mk 0) (hs0 i₁ i₂ heq)
    · exact absurd heq (h01 i₁ i₂)
    · exact absurd heq (h02 i₁ i₂)
    · exact absurd heq.symm (h01 i₂ i₁)
    · exact congrArg (Sum.inr ∘ Sigma.mk 1) (hs1 i₁ i₂ heq)
    · exact absurd heq (h12 i₁ i₂)
    · exact absurd heq.symm (h02 i₂ i₁)
    · exact absurd heq.symm (h12 i₂ i₁)
    · exact congrArg (Sum.inr ∘ Sigma.mk 2) (hs2 i₁ i₂ heq)

lemma eq_or_add_eq_of_min_sub_eq {a b s : ℕ} (ha : a ≤ s) (hb : b ≤ s)
    (h : min a (s - a) = min b (s - b)) : a = b ∨ a + b = s := by
  omega

lemma eq_of_min_pair_eq {c₀ c₁ s₀ s₁ i j : ℕ}
    (h0i : c₀ + i ≤ s₀) (h0j : c₀ + j ≤ s₀) (h1i : c₁ + i ≤ s₁) (h1j : c₁ + j ≤ s₁)
    (hs : s₀ + 2 * c₁ ≠ s₁ + 2 * c₀)
    (h0 : min (c₀ + i) (s₀ - (c₀ + i)) = min (c₀ + j) (s₀ - (c₀ + j)))
    (h1 : min (c₁ + i) (s₁ - (c₁ + i)) = min (c₁ + j) (s₁ - (c₁ + j))) : i = j := by
  rcases eq_or_add_eq_of_min_sub_eq h0i h0j h0 with h | h <;>
    rcases eq_or_add_eq_of_min_sub_eq h1i h1j h1 with h' | h' <;> omega

lemma eq_of_min_add_sub_eq {c₀ c₁ d₀ d₁ n i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (hs : d₀ + c₁ ≠ d₁ + c₀)
    (h0 : min (i + c₀) (d₀ + (n - i)) = min (j + c₀) (d₀ + (n - j)))
    (h1 : min (i + c₁) (d₁ + (n - i)) = min (j + c₁) (d₁ + (n - j))) : i = j := by
  omega

private lemma eq_or_add_eq_of_min_add_sub_eq {d n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : min i (d + (n - i)) = min j (d + (n - j))) : i = j ∨ i + j = d + n := by
  omega

lemma injective_of_theta_formulas {α : Type*} {a : Fin 3 → ℕ} {n₀ n₁ n₂ : ℕ}
    (hn0 : a 0 - 1 = n₀) (hn1 : a 1 - 1 = n₁) (hn2 : a 2 - 1 = n₂)
    (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) → α)
    (c0 c1 : α) (f0 f1 f2 : ℕ → α)
    (h_c0 : f (Sum.inl 0) = c0) (h_c1 : f (Sum.inl 1) = c1)
    (h_f0 : ∀ i : Fin (a 0 - 1), f (Sum.inr ⟨0, i⟩) = f0 i.1)
    (h_f1 : ∀ i : Fin (a 1 - 1), f (Sum.inr ⟨1, i⟩) = f1 i.1)
    (h_f2 : ∀ i : Fin (a 2 - 1), f (Sum.inr ⟨2, i⟩) = f2 i.1)
    (hc : c0 ≠ c1)
    (h_inl0 : ∀ i < n₀, c0 ≠ f0 i ∧ c1 ≠ f0 i)
    (h_inl1 : ∀ i < n₁, c0 ≠ f1 i ∧ c1 ≠ f1 i)
    (h_inl2 : ∀ i < n₂, c0 ≠ f2 i ∧ c1 ≠ f2 i)
    (hs0 : ∀ i₁ < n₀, ∀ i₂ < n₀, f0 i₁ = f0 i₂ → i₁ = i₂)
    (hs1 : ∀ i₁ < n₁, ∀ i₂ < n₁, f1 i₁ = f1 i₂ → i₁ = i₂)
    (hs2 : ∀ i₁ < n₂, ∀ i₂ < n₂, f2 i₁ = f2 i₂ → i₁ = i₂)
    (h01 : ∀ i₀ < n₀, ∀ i₁ < n₁, f0 i₀ ≠ f1 i₁)
    (h02 : ∀ i₀ < n₀, ∀ i₂ < n₂, f0 i₀ ≠ f2 i₂)
    (h12 : ∀ i₁ < n₁, ∀ i₂ < n₂, f1 i₁ ≠ f2 i₂) :
    Function.Injective f := by
  refine injective_of_theta_parts f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [h_c0, h_c1]
  · intro i; rw [h_c0, h_f0 i]; exact (h_inl0 i.1 (i.2.trans_eq hn0)).1
  · intro i; rw [h_c0, h_f1 i]; exact (h_inl1 i.1 (i.2.trans_eq hn1)).1
  · intro i; rw [h_c0, h_f2 i]; exact (h_inl2 i.1 (i.2.trans_eq hn2)).1
  · intro i; rw [h_c1, h_f0 i]; exact (h_inl0 i.1 (i.2.trans_eq hn0)).2
  · intro i; rw [h_c1, h_f1 i]; exact (h_inl1 i.1 (i.2.trans_eq hn1)).2
  · intro i; rw [h_c1, h_f2 i]; exact (h_inl2 i.1 (i.2.trans_eq hn2)).2
  · intro i₁ i₂ heq; rw [h_f0 i₁, h_f0 i₂] at heq
    exact Fin.ext (hs0 i₁.1 (i₁.2.trans_eq hn0) i₂.1 (i₂.2.trans_eq hn0) heq)
  · intro i₁ i₂ heq; rw [h_f1 i₁, h_f1 i₂] at heq
    exact Fin.ext (hs1 i₁.1 (i₁.2.trans_eq hn1) i₂.1 (i₂.2.trans_eq hn1) heq)
  · intro i₁ i₂ heq; rw [h_f2 i₁, h_f2 i₂] at heq
    exact Fin.ext (hs2 i₁.1 (i₁.2.trans_eq hn2) i₂.1 (i₂.2.trans_eq hn2) heq)
  · intro i₀ i₁; rw [h_f0 i₀, h_f1 i₁]; exact h01 i₀.1 (i₀.2.trans_eq hn0) i₁.1 (i₁.2.trans_eq hn1)
  · intro i₀ i₂; rw [h_f0 i₀, h_f2 i₂]; exact h02 i₀.1 (i₀.2.trans_eq hn0) i₂.1 (i₂.2.trans_eq hn2)
  · intro i₁ i₂; rw [h_f1 i₁, h_f2 i₂]; exact h12 i₁.1 (i₁.2.trans_eq hn1) i₂.1 (i₂.2.trans_eq hn2)

lemma theta_pqr_arms_spec (p q r : ℕ) (hq : 2 ≤ q) (a : Fin 3 → ℕ)
    (ha : a = ![p + 1, q - 1, r + 1]) :
    a 0 = p + 1 ∧ a 1 = q - 1 ∧ a 2 = r + 1 ∧
      a 0 - 1 = p ∧ a 1 - 1 = q - 2 ∧ a 2 - 1 = r := by
  subst ha
  have h0 : ![p + 1, q - 1, r + 1] 0 = p + 1 := rfl
  have h1 : ![p + 1, q - 1, r + 1] 1 = q - 1 := by simp
  have h2 : ![p + 1, q - 1, r + 1] 2 = r + 1 := rfl
  exact ⟨h0, h1, h2, by omega, by omega, by omega⟩

lemma isMetricGenerator_bicyclicTypeIII_pair_of_arm_heq {p q r : ℕ} (hq : 2 ≤ q)
    {w₁ w₂ : Fin (p + q + r)} (a : Fin 3 → ℕ) (ha : a = ![p + 1, q - 1, r + 1])
    {x₁ x₂ : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)}
    (hx₁ : HEq (bicyclicToTheta p q r hq w₁) x₁)
    (hx₂ : HEq (bicyclicToTheta p q r hq w₂) x₂)
    (hinj : Function.Injective fun z ↦ (thetaDist a x₁ z, thetaDist a x₂ z)) :
    (bicyclicTypeIII p q r).IsMetricGenerator ({w₁, w₂} : Set (Fin (p + q + r))) := by
  subst ha
  cases eq_of_heq hx₁
  cases eq_of_heq hx₂
  exact isMetricGenerator_bicyclicTypeIII_pair_of_thetaDist hq rfl rfl hinj

lemma bicyclicToTheta_arm0_heq {p q r : ℕ} (hq : 2 ≤ q) (a : Fin 3 → ℕ)
    (ha : a = ![p + 1, q - 1, r + 1]) {k : ℕ} (hk : k < p) (i : Fin (a 0 - 1)) (hi : i.1 = k) :
    HEq (bicyclicToTheta p q r hq ⟨k, by omega⟩)
      (Sum.inr ⟨0, i⟩ : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) := by
  subst ha
  rw [bicyclicToTheta_lt_p hq ⟨k, by omega⟩ (by simp; omega)]
  exact heq_of_eq (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm))))

lemma bicyclicToTheta_arm1_heq {p q r : ℕ} (hq : 2 ≤ q) (a : Fin 3 → ℕ)
    (ha : a = ![p + 1, q - 1, r + 1]) {k : ℕ} (hk : k < q - 2) (i : Fin (a 1 - 1))
    (hi : i.1 = k) :
    HEq (bicyclicToTheta p q r hq ⟨p + 1 + k, by omega⟩)
      (Sum.inr ⟨1, i⟩ : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) := by
  subst ha
  rw [bicyclicToTheta_mid hq ⟨p + 1 + k, by omega⟩ (by simp) (by simp; omega)]
  exact heq_of_eq (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hi])))))

lemma thetaDist_pair_inl_zero {a : Fin 3 → ℕ} {e₁ e₂ : Fin 3}
    (i₁ : Fin (a e₁ - 1)) (i₂ : Fin (a e₂ - 1)) {d01 d11 d02 d12 m : ℕ}
    (h01 : thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e₂, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e₂, i₂⟩) = d12)
    (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨e₂, i₂⟩) (Sum.inl 0)) =
      (min d01 (d11 + m), min d02 (d12 + m)) := by
  rw [thetaDist_inr_inl, thetaDist_inr_inl, h01, h11, h02, h12,
    thetaArmDist0_inl_zero, thetaArmDist1_inl_zero, hma, add_zero, add_zero]

lemma thetaDist_pair_inl_one {a : Fin 3 → ℕ} {e₁ e₂ : Fin 3}
    (i₁ : Fin (a e₁ - 1)) (i₂ : Fin (a e₂ - 1)) {d01 d11 d02 d12 m : ℕ}
    (h01 : thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e₂, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e₂, i₂⟩) = d12)
    (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨e₂, i₂⟩) (Sum.inl 1)) =
      (min (d01 + m) d11, min (d02 + m) d12) := by
  rw [thetaDist_inr_inl, thetaDist_inr_inl, h01, h11, h02, h12,
    thetaArmDist0_inl_one, thetaArmDist1_inl_one, hma, add_zero, add_zero]

lemma thetaDist_pair_ne_arm {a : Fin 3 → ℕ}
    {e₁ e₂ e : Fin 3} (h1 : e₁ ≠ e) (h2 : e₂ ≠ e)
    (i₁ : Fin (a e₁ - 1)) (i₂ : Fin (a e₂ - 1)) (i : Fin (a e - 1))
    {d01 d11 d02 d12 n m : ℕ}
    (h01 : thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e₂, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e₂, i₂⟩) = d12)
    (ha : a e = n) (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e, i⟩),
      thetaDist a (Sum.inr ⟨e₂, i₂⟩) (Sum.inr ⟨e, i⟩)) =
      (min (d01 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d11 + min (n - (i.1 + 1)) (m + (i.1 + 1))),
       min (d02 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d12 + min (n - (i.1 + 1)) (m + (i.1 + 1)))) := by
  rw [thetaDist_inr_inr_ne _ h1, thetaDist_inr_inr_ne _ h2,
    h01, h11, h02, h12, thetaArmDist0_inr_eq ha, thetaArmDist1_inr_eq ha, hma]

lemma thetaDist_pair_same_same {a : Fin 3 → ℕ} {e : Fin 3}
    (i₁ i₂ i : Fin (a e - 1)) {k₁ k₂ d01 d11 d02 d12 n m : ℕ}
    (hk1 : i₁.1 = k₁) (hk2 : i₂.1 = k₂)
    (h01 : thetaArmDist0 a (Sum.inr ⟨e, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e, i₂⟩) = d12)
    (ha : a e = n) (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i⟩),
      thetaDist a (Sum.inr ⟨e, i₂⟩) (Sum.inr ⟨e, i⟩)) =
      (min ((k₁ - i.1) + (i.1 - k₁))
           (min (d01 + min (i.1 + 1) (m + (n - (i.1 + 1))))
                (d11 + min (n - (i.1 + 1)) (m + (i.1 + 1)))),
       min ((k₂ - i.1) + (i.1 - k₂))
           (min (d02 + min (i.1 + 1) (m + (n - (i.1 + 1))))
                (d12 + min (n - (i.1 + 1)) (m + (i.1 + 1))))) := by
  rw [thetaDist_inr_inr_same, thetaDist_inr_inr_same, h01, h11, h02, h12,
    thetaArmDist0_inr_eq ha, thetaArmDist1_inr_eq ha, hma, hk1, hk2, nat_dist_eq, nat_dist_eq]

lemma thetaDist_pair_same_ne {a : Fin 3 → ℕ} {e₁ e₂ : Fin 3} (hne : e₂ ≠ e₁)
    (i₁ : Fin (a e₁ - 1)) (i₂ : Fin (a e₂ - 1)) (i : Fin (a e₁ - 1))
    {k₁ d01 d11 d02 d12 n m : ℕ} (hk1 : i₁.1 = k₁)
    (h01 : thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e₂, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e₂, i₂⟩) = d12)
    (ha : a e₁ = n) (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e₁, i⟩),
      thetaDist a (Sum.inr ⟨e₂, i₂⟩) (Sum.inr ⟨e₁, i⟩)) =
      (min ((k₁ - i.1) + (i.1 - k₁))
           (min (d01 + min (i.1 + 1) (m + (n - (i.1 + 1))))
                (d11 + min (n - (i.1 + 1)) (m + (i.1 + 1)))),
       min (d02 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d12 + min (n - (i.1 + 1)) (m + (i.1 + 1)))) := by
  rw [thetaDist_inr_inr_same, thetaDist_inr_inr_ne _ hne, h01, h11, h02, h12,
    thetaArmDist0_inr_eq ha, thetaArmDist1_inr_eq ha, hma, hk1, nat_dist_eq]

lemma thetaDist_pair_ne_same {a : Fin 3 → ℕ} {e₁ e₂ : Fin 3} (hne : e₁ ≠ e₂)
    (i₁ : Fin (a e₁ - 1)) (i₂ : Fin (a e₂ - 1)) (i : Fin (a e₂ - 1))
    {k₂ d01 d11 d02 d12 n m : ℕ} (hk2 : i₂.1 = k₂)
    (h01 : thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e₂, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e₂, i₂⟩) = d12)
    (ha : a e₂ = n) (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e₂, i⟩),
      thetaDist a (Sum.inr ⟨e₂, i₂⟩) (Sum.inr ⟨e₂, i⟩)) =
      (min (d01 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d11 + min (n - (i.1 + 1)) (m + (i.1 + 1))),
       min ((k₂ - i.1) + (i.1 - k₂))
           (min (d02 + min (i.1 + 1) (m + (n - (i.1 + 1))))
                (d12 + min (n - (i.1 + 1)) (m + (i.1 + 1))))) := by
  rw [thetaDist_inr_inr_ne _ hne, thetaDist_inr_inr_same, h01, h11, h02, h12,
    thetaArmDist0_inr_eq ha, thetaArmDist1_inr_eq ha, hma, hk2, nat_dist_eq]

/-! ### 2. Family A (`{0, (p + r) / 2}` for `1 ≤ r < p`, `r + 3 ≤ q`) -/

private lemma familyA_arm0_arm1_ne {p q r m d1 j₀ j₁ : ℕ}
    (hr : 1 ≤ r) (hrq : r + 3 ≤ q)
    (hm_lo : 2 * m ≤ p + r) (hm_hi : p + r ≤ 2 * m + 1)
    (hd1_lo : r + 1 ≤ d1) (hd1_hi : d1 ≤ r + 2)
    (hj0 : j₀ < p)
    (hx : min j₀ (d1 + (p - j₀)) = min (j₁ + 2) (d1 + (q - 2 - j₁)))
    (hy : (j₀ - m) + (m - j₀) = min (m + 2 + j₁) (p - m + (q - 2 - j₁))) : False := by
  set x := min j₀ (d1 + (p - j₀))
  set y := (j₀ - m) + (m - j₀)
  have hsum0 : x + y ≤ d1 + p - m := by dsimp only [x, y]; omega
  have hy_bound : y ≤ x + m := by dsimp only [x, y]; omega
  have hx1_ge2 : 2 ≤ min (j₁ + 2) (d1 + (q - 2 - j₁)) := by omega
  rcases le_or_gt (m + 2 + j₁) (p - m + (q - 2 - j₁)) with hcmp | hcmp
  · have hy_eq : y = m + 2 + j₁ := by rw [hy, min_eq_left hcmp]
    have hx_le : x ≤ j₁ + 2 := by rw [hx]; exact min_le_left _ _
    dsimp only [y] at hy_eq
    omega
  · have hy_eq : y = p - m + (q - 2 - j₁) := by rw [hy, min_eq_right hcmp.le]
    have hsum1 : min (j₁ + 2) (d1 + (q - 2 - j₁)) + (p - m + (q - 2 - j₁)) > d1 + p - m := by
      omega
    omega

/-- Resolving set $\{v_1, v_{\lfloor (p+r)/2 \rfloor + 1}\}$ for `bicyclicTypeIII p q r` whenever
`1 ≤ r < p` and `r + 3 ≤ q` (covering `q - r > 2` in Theorems 1, 2, and 3). -/
theorem isMetricGenerator_bicyclicTypeIII_familyA {p q r m : ℕ}
    (hr : 1 ≤ r) (hrp : r < p) (hrq : r + 3 ≤ q)
    (hm_lo : 2 * m ≤ p + r) (hm_hi : p + r ≤ 2 * m + 1) :
    (bicyclicTypeIII p q r).IsMetricGenerator
      ({⟨0, by omega⟩, ⟨m, by omega⟩} : Set (Fin (p + q + r))) := by
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 3 → ℕ, a = ![p + 1, q - 1, r + 1] := ⟨_, rfl⟩
  obtain ⟨ha0, ha1, ha2, ha0', ha1', ha2'⟩ := theta_pqr_arms_spec p q r (by omega) a ha_eq
  have hma : thetaMinArm a = r + 1 := thetaMinArm_eq_of_arms
    (by rw [ha0]; omega) (by rw [ha1]; omega) (by rw [ha2]) (Or.inr (Or.inr ha2))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (a 0 - 1), i₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨iₘ, hiₘ⟩ : ∃ iₘ : Fin (a 0 - 1), iₘ.1 = m := ⟨⟨m, by omega⟩, rfl⟩
  refine isMetricGenerator_bicyclicTypeIII_pair_of_arm_heq (by omega) a ha_eq
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) i₀ hi₀)
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) iₘ hiₘ) ?_
  obtain ⟨d1, hd1_def⟩ : ∃ d1 : ℕ, d1 = min p (r + 2) := ⟨_, rfl⟩
  have hd0_x1 : thetaArmDist0 a (Sum.inr ⟨0, i₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₀]; omega
  have hd1_x1 : thetaArmDist1 a (Sum.inr ⟨0, i₀⟩) = d1 := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₀, hd1_def]; omega
  have hd0_x2 : thetaArmDist0 a (Sum.inr ⟨0, iₘ⟩) = m + 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hiₘ]; omega
  have hd1_x2 : thetaArmDist1 a (Sum.inr ⟨0, iₘ⟩) = p - m := by
    rw [thetaArmDist1_inr_eq ha0, hma, hiₘ]; omega
  obtain ⟨hd1_lo, hd1_hi, hd1_p⟩ : r + 1 ≤ d1 ∧ d1 ≤ r + 2 ∧ d1 ≤ p := by rw [hd1_def]; omega
  have hf_inl0 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inl 0)) = (1, m + 1) :=
    (thetaDist_pair_inl_zero i₀ iₘ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf_inl1 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inl 1)) = (d1, p - m) :=
    (thetaDist_pair_inl_one i₀ iₘ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf0 : ∀ i : Fin (a 0 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inr ⟨0, i⟩)) =
      (min i.1 (d1 + (p - i.1)), (i.1 - m) + (m - i.1)) := fun i ↦ by
    have hi := i.2.trans_eq ha0'
    exact (thetaDist_pair_same_same i₀ iₘ i hi₀ hiₘ
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha0 hma).trans (Prod.ext (by omega) (by omega))
  have hf1 : ∀ i : Fin (a 1 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inr ⟨1, i⟩)) =
      (min (i.1 + 2) (d1 + (q - 2 - i.1)), min (i.1 + (m + 2)) (p - m + (q - 2 - i.1))) :=
    fun i ↦ by
      have hi := i.2.trans_eq ha1'
      exact (thetaDist_pair_ne_arm (by decide) (by decide) i₀ iₘ i
        hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha1 hma).trans (Prod.ext (by omega) (by omega))
  have hf2 : ∀ i : Fin (a 2 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inr ⟨2, i⟩)) =
      (i.1 + 2, p + r - m - i.1) := fun i ↦ by
    have hi := i.2.trans_eq ha2'
    exact (thetaDist_pair_ne_arm (by decide) (by decide) i₀ iₘ i
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha2 hma).trans (Prod.ext (by omega) (by omega))
  have hm1 : 1 ≤ m := by omega
  refine injective_of_theta_formulas ha0' ha1' ha2' _ (1, m + 1) (d1, p - m)
    (fun i ↦ (min i (d1 + (p - i)), (i - m) + (m - i)))
    (fun i ↦ (min (i + 2) (d1 + (q - 2 - i)), min (i + (m + 2)) (p - m + (q - 2 - i))))
    (fun i ↦ (i + 2, p + r - m - i))
    hf_inl0 hf_inl1 hf0 hf1 hf2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq] at heq
    rcases eq_or_add_eq_of_min_add_sub_eq (by omega) (by omega) heq.1 with hs | hs
    · exact hs
    · omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq] at heq
    exact eq_of_min_add_sub_eq (by omega) (by omega) (by omega) heq.1 heq.2
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₀ hj0 j₁ hj1 heq
    rw [Prod.mk.injEq] at heq
    exact familyA_arm0_arm1_ne hr hrq hm_lo hm_hi hd1_lo hd1_hi hj0 heq.1 (by omega)
  · intro j₀ hj0 j₂ hj2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₁ hj1 j₂ hj2 heq
    rw [Prod.mk.injEq] at heq
    have hx : j₁ + 2 = j₂ + 2 := by omega
    omega

/-! ### 3. Family B1 (`{0, p + 1}` for `1 ≤ r < p`, `q = r + 2`, `p ≠ q`) -/

/-- Resolving set $\{v_1, v_{p+2}\}$ for `bicyclicTypeIII p q r` when `1 ≤ r < p`, `q = r + 2`,
and `p ≠ q` (covering `q - r = 2` in Theorems 1 and 3). -/
theorem isMetricGenerator_bicyclicTypeIII_familyB1 {p q r : ℕ}
    (hr : 1 ≤ r) (hrp : r < p) (hq : q = r + 2) (hpq : p ≠ q) :
    (bicyclicTypeIII p q r).IsMetricGenerator
      ({⟨0, by omega⟩, ⟨p + 1, by omega⟩} : Set (Fin (p + q + r))) := by
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 3 → ℕ, a = ![p + 1, q - 1, r + 1] := ⟨_, rfl⟩
  obtain ⟨ha0, ha1, ha2, ha0', _, ha2'⟩ := theta_pqr_arms_spec p q r (by omega) a ha_eq
  have ha1' : a 1 - 1 = r := by omega
  have hma : thetaMinArm a = r + 1 := thetaMinArm_eq_of_arms
    (by rw [ha0]; omega) (by rw [ha1]; omega) (by rw [ha2]) (Or.inr (Or.inr ha2))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (a 0 - 1), i₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (a 1 - 1), j₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  refine isMetricGenerator_bicyclicTypeIII_pair_of_arm_heq (by omega) a ha_eq
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) i₀ hi₀)
    (bicyclicToTheta_arm1_heq (by omega) a ha_eq (by omega) j₀ hj₀) ?_
  obtain ⟨d1, hd1_def⟩ : ∃ d1 : ℕ, d1 = min p (r + 2) := ⟨_, rfl⟩
  have hd0_x1 : thetaArmDist0 a (Sum.inr ⟨0, i₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₀]; omega
  have hd1_x1 : thetaArmDist1 a (Sum.inr ⟨0, i₀⟩) = d1 := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₀, hd1_def]; omega
  have hd0_x2 : thetaArmDist0 a (Sum.inr ⟨1, j₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha1, hma, hj₀]; omega
  have hd1_x2 : thetaArmDist1 a (Sum.inr ⟨1, j₀⟩) = r := by
    rw [thetaArmDist1_inr_eq ha1, hma, hj₀]; omega
  obtain ⟨hd1_lo, hd1_hi, hd1_p⟩ : r + 1 ≤ d1 ∧ d1 ≤ r + 2 ∧ d1 ≤ p := by rw [hd1_def]; omega
  have hf_inl0 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inl 0)) = (1, 1) :=
    (thetaDist_pair_inl_zero i₀ j₀ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf_inl1 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inl 1)) = (d1, r) :=
    (thetaDist_pair_inl_one i₀ j₀ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf0 : ∀ i : Fin (a 0 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inr ⟨0, i⟩)) =
      (min i.1 (d1 + (p - i.1)), min (i.1 + 2) (r + (p - i.1))) := fun i ↦ by
    have hi := i.2.trans_eq ha0'
    exact (thetaDist_pair_same_ne (by decide) i₀ j₀ i hi₀
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha0 hma).trans (Prod.ext (by omega) (by omega))
  have hf1 : ∀ i : Fin (a 1 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inr ⟨1, i⟩)) =
      (min (i.1 + 2) (d1 + (r - i.1)), i.1) := fun i ↦ by
    have hi := i.2.trans_eq ha1'
    exact (thetaDist_pair_ne_same (by decide) i₀ j₀ i hj₀
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha1 hma).trans (Prod.ext (by omega) (by omega))
  have hf2 : ∀ i : Fin (a 2 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inr ⟨2, i⟩)) =
      (i.1 + 2, i.1 + 2) := fun i ↦ by
    have hi := i.2.trans_eq ha2'
    exact (thetaDist_pair_ne_arm (by decide) (by decide) i₀ j₀ i
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha2 hma).trans (Prod.ext (by omega) (by omega))
  refine injective_of_theta_formulas ha0' ha1' ha2' _ (1, 1) (d1, r)
    (fun i ↦ (min i (d1 + (p - i)), min (i + 2) (r + (p - i))))
    (fun i ↦ (min (i + 2) (d1 + (r - i)), i))
    (fun i ↦ (i + 2, i + 2))
    hf_inl0 hf_inl1 hf0 hf1 hf2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq] at heq
    have h0' : min (i₁ + 0) (d1 + (p - i₁)) = min (i₂ + 0) (d1 + (p - i₂)) := by
      simpa only [add_zero] using heq.1
    exact eq_of_min_add_sub_eq (c₀ := 0) (c₁ := 2) (d₀ := d1) (d₁ := r) (n := p)
      (i := i₁) (j := i₂) (by omega) (by omega) (by omega) h0' heq.2
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₀' hj0' j₁ hj1 heq
    rw [Prod.mk.injEq] at heq
    have hy : j₀' + 2 = j₁ := by omega
    omega
  · intro j₀' hj0' j₂ hj2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₁ hj1 j₂ hj2 heq; rw [Prod.mk.injEq] at heq; omega

/-! ### 4. Family B2 (`{0, p + 1}` for `1 ≤ p = r`, `p + 3 ≤ q`, `q ≠ p + 4`) -/

private lemma familyB2_formulas_inj {p q c2 : ℕ} {a : Fin 3 → ℕ}
    (ha0' : a 0 - 1 = p) (ha1' : a 1 - 1 = q - 2) (ha2' : a 2 - 1 = p)
    (hp : 1 ≤ p) (hq : p + 3 ≤ q) (hq4 : q ≠ p + 4) (hc2_lo : p + 1 ≤ c2) (hc2_hi : c2 ≤ p + 2)
    (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) → ℕ × ℕ)
    (hf_inl0 : f (Sum.inl 0) = (1, 1)) (hf_inl1 : f (Sum.inl 1) = (p, c2))
    (hf0 : ∀ i : Fin (a 0 - 1), f (Sum.inr ⟨0, i⟩) = (i.1, i.1 + 2))
    (hf1 : ∀ i : Fin (a 1 - 1), f (Sum.inr ⟨1, i⟩) =
      (min (i.1 + 2) (p + (q - 2 - i.1)), min i.1 (c2 + (q - 2 - i.1))))
    (hf2 : ∀ i : Fin (a 2 - 1), f (Sum.inr ⟨2, i⟩) = (i.1 + 2, i.1 + 2)) :
    Function.Injective f := by
  refine injective_of_theta_formulas ha0' ha1' ha2' f (1, 1) (p, c2)
    (fun i ↦ (i, i + 2))
    (fun i ↦ (min (i + 2) (p + (q - 2 - i)), min i (c2 + (q - 2 - i))))
    (fun i ↦ (i + 2, i + 2))
    hf_inl0 hf_inl1 hf0 hf1 hf2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq] at heq
    have h1' : min (i₁ + 0) (c2 + (q - 2 - i₁)) = min (i₂ + 0) (c2 + (q - 2 - i₂)) := by
      simpa only [add_zero] using heq.2
    exact eq_of_min_add_sub_eq (c₀ := 2) (c₁ := 0) (d₀ := p) (d₁ := c2) (n := q - 2)
      (i := i₁) (j := i₂) (by omega) (by omega) (by omega) heq.1 h1'
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₀' hj0' j₁ hj1 heq
    rw [Prod.mk.injEq] at heq
    have hfst : j₁ + 2 = j₀' := by omega
    omega
  · intro j₀' hj0' j₂ hj2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₁ hj1 j₂ hj2 heq; rw [Prod.mk.injEq] at heq; omega

private lemma familyB2_hf1_fst (p q i : ℕ) (hp : 1 ≤ p) :
    min (1 + min (i + 1) (p + 1 + (q - 1 - (i + 1))))
        (p + min (q - 1 - (i + 1)) (p + 1 + (i + 1))) =
      min (i + 2) (p + (q - 2 - i)) := by
  omega

private lemma familyB2_hf1_snd (p q c2 i : ℕ) (hp : 1 ≤ p) (hc2 : c2 ≤ p + 2) :
    min ((0 - i) + (i - 0))
        (min (1 + min (i + 1) (p + 1 + (q - 1 - (i + 1))))
             (c2 + min (q - 1 - (i + 1)) (p + 1 + (i + 1)))) =
      min i (c2 + (q - 2 - i)) := by
  omega

private lemma familyB2_hf0_fst {p i : ℕ} (hp : 1 ≤ p) (hi : i < p) :
    min ((0 - i) + (i - 0))
        (min (1 + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
             (p + min (p + 1 - (i + 1)) (p + 1 + (i + 1)))) = i := by
  omega

private lemma familyB2_hf0_snd {p c2 i : ℕ} (hp : 1 ≤ p) (hc2 : p + 1 ≤ c2) (hi : i < p) :
    min (1 + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
        (c2 + min (p + 1 - (i + 1)) (p + 1 + (i + 1))) = i + 2 := by
  omega

private lemma familyB2_hf2_fst {p i : ℕ} (hi : i < p) :
    min (1 + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
        (p + min (p + 1 - (i + 1)) (p + 1 + (i + 1))) = i + 2 := by
  omega

private lemma familyB2_hf2_snd {p c2 i : ℕ} (hc2 : p + 1 ≤ c2) (hi : i < p) :
    min (1 + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
        (c2 + min (p + 1 - (i + 1)) (p + 1 + (i + 1))) = i + 2 := by
  omega

/-- Resolving set $\{v_1, v_{p+2}\}$ for `bicyclicTypeIII p q r` when `1 ≤ p = r`, `p + 3 ≤ q`,
and `q ≠ p + 4` (covering Theorem 4 Part 2). -/
theorem isMetricGenerator_bicyclicTypeIII_familyB2 {p q r : ℕ}
    (hp : 1 ≤ p) (hpr : r = p) (hq : p + 3 ≤ q) (hq4 : q ≠ p + 4) :
    (bicyclicTypeIII p q r).IsMetricGenerator
      ({⟨0, by omega⟩, ⟨p + 1, by omega⟩} : Set (Fin (p + q + r))) := by
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 3 → ℕ, a = ![p + 1, q - 1, r + 1] := ⟨_, rfl⟩
  obtain ⟨ha0, ha1, ha2_raw, ha0', ha1', ha2_raw'⟩ := theta_pqr_arms_spec p q r (by omega) a ha_eq
  have ha2 : a 2 = p + 1 := by rw [ha2_raw, hpr]
  have ha2' : a 2 - 1 = p := by rw [ha2_raw', hpr]
  have hma : thetaMinArm a = p + 1 :=
    thetaMinArm_eq_of_arms (by rw [ha0]) (by rw [ha1]; omega) (by rw [ha2]) (Or.inl ha0)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (a 0 - 1), i₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (a 1 - 1), j₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  refine isMetricGenerator_bicyclicTypeIII_pair_of_arm_heq (by omega) a ha_eq
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) i₀ hi₀)
    (bicyclicToTheta_arm1_heq (by omega) a ha_eq (by omega) j₀ hj₀) ?_
  obtain ⟨c2, hc2_def⟩ : ∃ c2 : ℕ, c2 = min (q - 2) (p + 2) := ⟨_, rfl⟩
  have hd0_x1 : thetaArmDist0 a (Sum.inr ⟨0, i₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₀]; omega
  have hd1_x1 : thetaArmDist1 a (Sum.inr ⟨0, i₀⟩) = p := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₀]; omega
  have hd0_x2 : thetaArmDist0 a (Sum.inr ⟨1, j₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha1, hma, hj₀]; omega
  have hd1_x2 : thetaArmDist1 a (Sum.inr ⟨1, j₀⟩) = c2 := by
    rw [thetaArmDist1_inr_eq ha1, hma, hj₀, hc2_def]; omega
  obtain ⟨hc2_lo, hc2_hi⟩ : p + 1 ≤ c2 ∧ c2 ≤ p + 2 := by rw [hc2_def]; omega
  have hf_inl0 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inl 0)) = (1, 1) :=
    (thetaDist_pair_inl_zero i₀ j₀ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf_inl1 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inl 1)) = (p, c2) :=
    (thetaDist_pair_inl_one i₀ j₀ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf0 : ∀ i : Fin (a 0 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inr ⟨0, i⟩)) = (i.1, i.1 + 2) := fun i ↦ by
    have hi := i.2.trans_eq ha0'
    exact (thetaDist_pair_same_ne (by decide) i₀ j₀ i hi₀
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha0 hma).trans
      (Prod.ext (familyB2_hf0_fst hp hi) (familyB2_hf0_snd hp hc2_lo hi))
  have hf1 : ∀ i : Fin (a 1 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inr ⟨1, i⟩)) =
      (min (i.1 + 2) (p + (q - 2 - i.1)), min i.1 (c2 + (q - 2 - i.1))) := fun i ↦ by
    exact (thetaDist_pair_ne_same (by decide) i₀ j₀ i hj₀
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha1 hma).trans
      (Prod.ext (familyB2_hf1_fst p q i.1 hp) (familyB2_hf1_snd p q c2 i.1 hp hc2_hi))
  have hf2 : ∀ i : Fin (a 2 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inr ⟨2, i⟩)) = (i.1 + 2, i.1 + 2) := fun i ↦ by
    have hi := i.2.trans_eq ha2'
    exact (thetaDist_pair_ne_arm (by decide) (by decide) i₀ j₀ i
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha2 hma).trans
      (Prod.ext (familyB2_hf2_fst hi) (familyB2_hf2_snd hc2_lo hi))
  exact familyB2_formulas_inj ha0' ha1' ha2' hp hq hq4 hc2_lo hc2_hi
    (fun z ↦ (thetaDist a (Sum.inr ⟨0, i₀⟩) z, thetaDist a (Sum.inr ⟨1, j₀⟩) z))
    hf_inl0 hf_inl1 hf0 hf1 hf2

/-! ### 5. Family E (`{0, (p + q) / 2 - 1}` for `q - r < 2`, `4 ≤ p + q`) -/

private lemma familyE_arm0_arm2_ne {p q r m d1 j₀ j₂ : ℕ}
    (hq : 2 ≤ q) (hqr : q ≤ r + 1) (hm_lo : 2 * m ≤ p + q) (hm_hi : p + q ≤ 2 * m + 1)
    (hd1_lo : q - 1 ≤ d1) (hd1_hi : d1 ≤ q) (hmp : m ≤ p) (hm2 : 2 ≤ m)
    (hj0 : j₀ < p) (hj2 : j₂ < r)
    (hx : min j₀ (d1 + (p - j₀)) = min (j₂ + 2) (d1 + (r - j₂)))
    (hy : (j₀ - (m - 1)) + (m - 1 - j₀) = min (m + 1 + j₂) (p + 1 - m + (r - j₂))) :
    False := by
  set x := min j₀ (d1 + (p - j₀))
  set y := (j₀ - (m - 1)) + (m - 1 - j₀)
  have hsum0 : x + y ≤ d1 + p - (m - 1) := by dsimp only [x, y]; omega
  have hy_bound : y ≤ x + (m - 1) := by dsimp only [x, y]; omega
  have hx2_ge2 : 2 ≤ min (j₂ + 2) (d1 + (r - j₂)) := by omega
  rcases le_or_gt (m + 1 + j₂) (p + 1 - m + (r - j₂)) with hcmp | hcmp
  · have hy_eq : y = m + 1 + j₂ := by rw [hy, min_eq_left hcmp]
    have hx_le : x ≤ j₂ + 2 := by rw [hx]; exact min_le_left _ _
    dsimp only [y] at hy_eq
    omega
  · have hy_eq : y = p + 1 - m + (r - j₂) := by rw [hy, min_eq_right hcmp.le]
    have hsum2 : min (j₂ + 2) (d1 + (r - j₂)) + (p + 1 - m + (r - j₂)) > d1 + p - (m - 1) := by
      omega
    omega

private lemma familyE_formulas_inj {p q r m d1 : ℕ} {a : Fin 3 → ℕ}
    (ha0' : a 0 - 1 = p) (ha1' : a 1 - 1 = q - 2) (ha2' : a 2 - 1 = r)
    (hq : 2 ≤ q) (hqr : q ≤ r + 1)
    (hm_lo : 2 * m ≤ p + q) (hm_hi : p + q ≤ 2 * m + 1)
    (hd1_lo : q - 1 ≤ d1) (hd1_hi : d1 ≤ q) (hd1_2 : 2 ≤ d1)
    (hmp : m ≤ p) (hm2 : 2 ≤ m)
    (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) → ℕ × ℕ)
    (hf_inl0 : f (Sum.inl 0) = (1, m)) (hf_inl1 : f (Sum.inl 1) = (d1, p + 1 - m))
    (hf0 : ∀ i : Fin (a 0 - 1), f (Sum.inr ⟨0, i⟩) =
      (min i.1 (d1 + (p - i.1)), (i.1 - (m - 1)) + (m - 1 - i.1)))
    (hf1 : ∀ i : Fin (a 1 - 1), f (Sum.inr ⟨1, i⟩) = (i.1 + 2, p + q - 1 - m - i.1))
    (hf2 : ∀ i : Fin (a 2 - 1), f (Sum.inr ⟨2, i⟩) =
      (min (i.1 + 2) (d1 + (r - i.1)), min (i.1 + (m + 1)) (p + 1 - m + (r - i.1)))) :
    Function.Injective f := by
  refine injective_of_theta_formulas ha0' ha1' ha2' f (1, m) (d1, p + 1 - m)
    (fun i ↦ (min i (d1 + (p - i)), (i - (m - 1)) + (m - 1 - i)))
    (fun i ↦ (i + 2, p + q - 1 - m - i))
    (fun i ↦ (min (i + 2) (d1 + (r - i)), min (i + (m + 1)) (p + 1 - m + (r - i))))
    hf_inl0 hf_inl1 hf0 hf1 hf2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq] at heq
    rcases eq_or_add_eq_of_min_add_sub_eq (by omega) (by omega) heq.1 with hs | hs
    · exact hs
    · omega
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq] at heq
    have hd_strict : d1 + 2 * m ≠ p + 2 := by omega
    exact eq_of_min_add_sub_eq (n := r) (by omega) (by omega) (by omega) heq.1 heq.2
  · intro j₀ hj0 j₁ hj1 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₀ hj0 j₂ hj2 heq
    rw [Prod.mk.injEq] at heq
    exact familyE_arm0_arm2_ne hq hqr hm_lo hm_hi hd1_lo hd1_hi hmp hm2 hj0 hj2
      heq.1 (by omega)
  · intro j₁ hj1 j₂ hj2 heq
    rw [Prod.mk.injEq] at heq
    have hx : j₁ + 2 = j₂ + 2 := by omega
    omega

/-- Resolving set $\{v_1, v_{\lfloor (p+q)/2 \rfloor}\}$ for `bicyclicTypeIII p q r` when
`1 ≤ r`, `2 ≤ q ≤ r + 1`, `r ≤ p ∨ p = q`, and `4 ≤ p + q` (covering `q - r < 2` in Theorems 2, 3,
and 4, as well as Section 3 Logistics `C_{5, 3, 4}`). -/
theorem isMetricGenerator_bicyclicTypeIII_familyE {p q r m : ℕ}
    (hr : 1 ≤ r) (hq : 2 ≤ q) (hqr : q ≤ r + 1) (hpr : r ≤ p ∨ p = q) (hpq4 : 4 ≤ p + q)
    (hm_lo : 2 * m ≤ p + q) (hm_hi : p + q ≤ 2 * m + 1) :
    (bicyclicTypeIII p q r).IsMetricGenerator
      ({⟨0, by omega⟩, ⟨m - 1, by omega⟩} : Set (Fin (p + q + r))) := by
  have hp2 : 2 ≤ p := by rcases hpr with h | h <;> omega
  have hm2 : 2 ≤ m := by omega
  have hmp : m ≤ p := by rcases hpr with h | h <;> omega
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 3 → ℕ, a = ![p + 1, q - 1, r + 1] := ⟨_, rfl⟩
  obtain ⟨ha0, ha1, ha2, ha0', ha1', ha2'⟩ := theta_pqr_arms_spec p q r hq a ha_eq
  have hq_le_p : q - 1 ≤ p + 1 := by rcases hpr with h | h <;> omega
  have hma : thetaMinArm a = q - 1 :=
    thetaMinArm_eq_of_arms (by rw [ha0]; omega) (by rw [ha1]) (by rw [ha2]; omega)
      (Or.inr (Or.inl ha1))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (a 0 - 1), i₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨iₘ, hiₘ⟩ : ∃ iₘ : Fin (a 0 - 1), iₘ.1 = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
  refine isMetricGenerator_bicyclicTypeIII_pair_of_arm_heq hq a ha_eq
    (bicyclicToTheta_arm0_heq hq a ha_eq (by omega) i₀ hi₀)
    (bicyclicToTheta_arm0_heq hq a ha_eq (by omega) iₘ hiₘ) ?_
  obtain ⟨d1, hd1_def⟩ : ∃ d1 : ℕ, d1 = min p q := ⟨_, rfl⟩
  have hd0_x1 : thetaArmDist0 a (Sum.inr ⟨0, i₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₀]; omega
  have hd1_x1 : thetaArmDist1 a (Sum.inr ⟨0, i₀⟩) = d1 := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₀, hd1_def]; omega
  have hd0_x2 : thetaArmDist0 a (Sum.inr ⟨0, iₘ⟩) = m := by
    rw [thetaArmDist0_inr_eq ha0, hma, hiₘ]; omega
  have hd1_x2 : thetaArmDist1 a (Sum.inr ⟨0, iₘ⟩) = p + 1 - m := by
    rw [thetaArmDist1_inr_eq ha0, hma, hiₘ]; omega
  obtain ⟨hd1_lo, hd1_hi, hd1_p⟩ : q - 1 ≤ d1 ∧ d1 ≤ q ∧ d1 ≤ p := by
    rw [hd1_def]; rcases hpr with h | h <;> omega
  have hd1_2 : 2 ≤ d1 := by rw [hd1_def]; omega
  have hf_inl0 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inl 0)) = (1, m) :=
    (thetaDist_pair_inl_zero i₀ iₘ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf_inl1 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inl 1)) = (d1, p + 1 - m) :=
    (thetaDist_pair_inl_one i₀ iₘ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf0 : ∀ i : Fin (a 0 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inr ⟨0, i⟩)) =
      (min i.1 (d1 + (p - i.1)), (i.1 - (m - 1)) + (m - 1 - i.1)) := fun i ↦ by
    have hi := i.2.trans_eq ha0'
    exact (thetaDist_pair_same_same i₀ iₘ i hi₀ hiₘ
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha0 hma).trans (Prod.ext (by omega) (by omega))
  have hf1 : ∀ i : Fin (a 1 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inr ⟨1, i⟩)) =
      (i.1 + 2, p + q - 1 - m - i.1) := fun i ↦ by
    have hi := i.2.trans_eq ha1'
    exact (thetaDist_pair_ne_arm (by decide) (by decide) i₀ iₘ i
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha1 hma).trans (Prod.ext (by omega) (by omega))
  have hf2 : ∀ i : Fin (a 2 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inr ⟨2, i⟩)) =
      (min (i.1 + 2) (d1 + (r - i.1)), min (i.1 + (m + 1)) (p + 1 - m + (r - i.1))) := fun i ↦ by
    have hi := i.2.trans_eq ha2'
    exact (thetaDist_pair_ne_arm (by decide) (by decide) i₀ iₘ i
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha2 hma).trans (Prod.ext (by omega) (by omega))
  exact familyE_formulas_inj ha0' ha1' ha2' hq hqr hm_lo hm_hi
    hd1_lo hd1_hi hd1_2 hmp hm2 _ hf_inl0 hf_inl1 hf0 hf1 hf2

end Papers.arxiv_2409_02947

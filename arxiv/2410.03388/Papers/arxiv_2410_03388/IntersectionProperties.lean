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

public import Papers.arxiv_2410_03388.CardinalityCounterexamples

/-!
# One-Point and Finite Intersection Properties (Section 3.4)

This module formalizes the one-point intersection property (OIP) and finite intersection property
(FIP) criteria of Tetenov and Drozdov (`arXiv:2410.03388v1`, Corollary 12, `230823.tex:679-684`):
1. Piecewise and neighbor-face definitions (`HasPiecewiseOIP`, `HasNeighborOIP`,
   `HasPiecewiseFIP`, `HasNeighborFIP`) and the bridge `digitSim_inter_eq_image_interSet`
   (`HasNeighborOIP.hasPiecewiseOIP`, `HasNeighborFIP.hasPiecewiseFIP`).
2. Sharp sufficiency for OIP (`oip_of_disjoint_chains`) with non-vacuity check
   (`oip_of_disjoint_chains_witness`), plus counterexample (`cor13_1_oip_counterexample`)
   to the literal OIP characterization in `230823.tex:679-680`.
3. Sharp iff characterization for neighbor FIP (`hasNeighborFIP_iff`), together with
   counterexamples to the literal `α = 0` omission (`cor13_2_fip_counterexample`,
   `230823.tex:682`) and to piecewise vs neighbor equivalence
   (`cor13_2_piecewise_ne_neighbor_counterexample`).
-/

open Set Metric MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2410_03388

public section

/-! ### Piecewise and Neighbor Intersection Properties and Bridge Lemmas -/

/-- Piecewise one-point intersection property (OIP): distinct first-level pieces $S_{d_1}(K)$
and $S_{d_2}(K)$ intersect in at most one point. -/
def HasPiecewiseOIP {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ)) : Prop :=
  ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
    (digitSim n d₁ '' fractalCube n D ∩ digitSim n d₂ '' fractalCube n D).Subsingleton

lemma hasPiecewiseOIP_def {k n : ℕ} (D : Finset (Fin k → ℤ)) :
    HasPiecewiseOIP n D =
      (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
        (digitSim n d₁ '' fractalCube n D ∩ digitSim n d₂ '' fractalCube n D).Subsingleton) := by
  unfold HasPiecewiseOIP; rfl

/-- Neighbor-face one-point intersection property (OIP): for every nonzero face code
$\bm{\alpha} \in A_k \setminus \{0\}$, $F_{\bm{\alpha}} = K \cap (K + \bm{\alpha})$ contains
at most one point. -/
def HasNeighborOIP {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ)) : Prop :=
  ∀ α : FaceCode k, α ≠ 0 → (interSet n D D α).Subsingleton

lemma hasNeighborOIP_def {k n : ℕ} (D : Finset (Fin k → ℤ)) :
    HasNeighborOIP n D = (∀ α : FaceCode k, α ≠ 0 → (interSet n D D α).Subsingleton) := by
  unfold HasNeighborOIP; rfl

/-- Piecewise finite intersection property (FIP): distinct first-level pieces $S_{d_1}(K)$
and $S_{d_2}(K)$ have finite intersection. -/
def HasPiecewiseFIP {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ)) : Prop :=
  ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
    (digitSim n d₁ '' fractalCube n D ∩ digitSim n d₂ '' fractalCube n D).Finite

lemma hasPiecewiseFIP_def {k n : ℕ} (D : Finset (Fin k → ℤ)) :
    HasPiecewiseFIP n D =
      (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
        (digitSim n d₁ '' fractalCube n D ∩ digitSim n d₂ '' fractalCube n D).Finite) := by
  unfold HasPiecewiseFIP; rfl

/-- Neighbor-face finite intersection property (FIP): for every nonzero face code
$\bm{\alpha} \in A_k \setminus \{0\}$, $F_{\bm{\alpha}} = K \cap (K + \bm{\alpha})$ is
finite. -/
def HasNeighborFIP {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ)) : Prop :=
  ∀ α : FaceCode k, α ≠ 0 → (interSet n D D α).Finite

lemma hasNeighborFIP_def {k n : ℕ} (D : Finset (Fin k → ℤ)) :
    HasNeighborFIP n D = (∀ α : FaceCode k, α ≠ 0 → (interSet n D D α).Finite) := by
  unfold HasNeighborFIP; rfl

private lemma digitSim_inter_empty_of_coord_gt_one {k n : ℕ} (hn : 2 ≤ n)
    {D : Finset (Fin k → ℤ)} (hD : IsDigitSet n D) {d₁ d₂ : Fin k → ℤ} {i : Fin k}
    (hi : 1 < |d₂ i - d₁ i|) :
    digitSim n d₁ '' fractalCube n D ∩ digitSim n d₂ '' fractalCube n D = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hxy⟩⟩
  have hP₁ := mem_unitCube_iff.mp (fractalCube_subset_unitCube hn hD hy₁) i
  have hP₂ := mem_unitCube_iff.mp (fractalCube_subset_unitCube hn hD hy₂) i
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) hxy
  simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul] at hcoord
  have hmul := congr_arg ((n : ℝ) * ·) hcoord
  rw [mul_inv_cancel_left₀ hn0, mul_inv_cancel_left₀ hn0] at hmul
  have hdiff : ((d₂ i - d₁ i : ℤ) : ℝ) = y₁ i - y₂ i := by push_cast; linarith
  have hle1 : |d₂ i - d₁ i| ≤ 1 := by
    have habs : |((d₂ i - d₁ i : ℤ) : ℝ)| ≤ 1 := by
      rw [hdiff, abs_le]
      exact ⟨by linarith [hP₁.1, hP₂.2], by linarith [hP₁.2, hP₂.1]⟩
    exact_mod_cast habs
  omega

/-- Bridge between first-level piece intersections $S_{d_1}(K) \cap S_{d_2}(K)$ and neighbor
intersections $F_{\bm{\alpha}}$ when $d_2 - d_1 = \bm{\alpha}$. -/
theorem digitSim_inter_eq_image_interSet {k n : ℕ} (hn : 2 ≤ n) (D : Finset (Fin k → ℤ))
    {d₁ d₂ : Fin k → ℤ} {α : FaceCode k} (hα : d₂ - d₁ = α.val) :
    digitSim n d₁ '' fractalCube n D ∩ digitSim n d₂ '' fractalCube n D =
      digitSim n d₁ '' interSet n D D α := by
  ext x
  simp only [mem_inter_iff, mem_image, mem_interSet_iff]
  constructor
  · rintro ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hxy⟩⟩
    have hy_eq : y₂ = y₁ - α.toVec := by
      have h2 : y₁ + toEuc d₁ = y₂ + toEuc d₂ := by
        have h0 := congr_arg ((n : ℝ) • ·) hxy
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        simp only [digitSim_apply, smul_smul, mul_inv_cancel₀ hn0, one_smul] at h0
        exact h0.symm
      ext i
      have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) h2
      have hai := congr_fun hα i
      simp only [PiLp.add_apply, PiLp.sub_apply, toEuc_apply, FaceCode.toVec_apply,
        Pi.sub_apply] at hcoord hai ⊢
      have : (d₂ i : ℝ) - (d₁ i : ℝ) = (α.val i : ℝ) := by exact_mod_cast hai
      linarith
    exact ⟨y₁, ⟨hy₁, hy_eq ▸ hy₂⟩, rfl⟩
  · rintro ⟨y₁, ⟨hy₁, hy₂⟩, rfl⟩
    refine ⟨⟨y₁, hy₁, rfl⟩, ⟨y₁ - α.toVec, hy₂, ?_⟩⟩
    rw [digitSim_apply, digitSim_apply]
    congr 1
    ext i
    have hai := congr_fun hα i
    simp only [PiLp.add_apply, PiLp.sub_apply, toEuc_apply, FaceCode.toVec_apply,
      Pi.sub_apply] at hai ⊢
    have : (d₂ i : ℝ) - (d₁ i : ℝ) = (α.val i : ℝ) := by exact_mod_cast hai
    linarith

theorem HasNeighborOIP.hasPiecewiseOIP {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) (h : HasNeighborOIP n D) : HasPiecewiseOIP n D := by
  rw [hasPiecewiseOIP_def]
  intro d₁ _ d₂ _ hne
  by_cases hfc : ∀ i : Fin k, d₂ i - d₁ i = -1 ∨ d₂ i - d₁ i = 0 ∨ d₂ i - d₁ i = 1
  · let α : FaceCode k := ⟨d₂ - d₁, hfc⟩
    have hα : α ≠ 0 := by
      intro h0
      apply hne
      ext i
      have hi := congr_arg (fun c : FaceCode k ↦ c.val i) h0
      simp only [α, Pi.sub_apply, FaceCode.zero_val] at hi
      omega
    rw [digitSim_inter_eq_image_interSet hn D (α := α) rfl]
    exact (h α hα).image _
  · push Not at hfc
    obtain ⟨i, hi⟩ := hfc
    have hgt : 1 < |d₂ i - d₁ i| := by
      rw [lt_abs]
      omega
    rw [digitSim_inter_empty_of_coord_gt_one hn hD hgt]
    exact Set.subsingleton_empty

theorem HasNeighborFIP.hasPiecewiseFIP {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) (h : HasNeighborFIP n D) : HasPiecewiseFIP n D := by
  rw [hasPiecewiseFIP_def]
  intro d₁ _ d₂ _ hne
  by_cases hfc : ∀ i : Fin k, d₂ i - d₁ i = -1 ∨ d₂ i - d₁ i = 0 ∨ d₂ i - d₁ i = 1
  · let α : FaceCode k := ⟨d₂ - d₁, hfc⟩
    have hα : α ≠ 0 := by
      intro h0
      apply hne
      ext i
      have hi := congr_arg (fun c : FaceCode k ↦ c.val i) h0
      simp only [α, Pi.sub_apply, FaceCode.zero_val] at hi
      omega
    rw [digitSim_inter_eq_image_interSet hn D (α := α) rfl]
    exact (h α hα).image _
  · push Not at hfc
    obtain ⟨i, hi⟩ := hfc
    have hgt : 1 < |d₂ i - d₁ i| := by
      rw [lt_abs]
      omega
    rw [digitSim_inter_empty_of_coord_gt_one hn hD hgt]
    exact Set.finite_empty

lemma HasNeighborOIP.hasNeighborFIP {k n : ℕ} {D : Finset (Fin k → ℤ)}
    (h : HasNeighborOIP n D) : HasNeighborFIP n D :=
  fun α hα ↦ (h α hα).finite

/-! ### Repaired Corollary 12.1 (OIP): Shortcut-Free Chain Criterion -/

/-- Repaired Corollary 12.1 (`230823.tex:679-680`): if every nonempty vertex $\bm{\alpha} \ne 0$
in $\Gamma_\Sigma$ spans a shortcut-free chain $\bm{\alpha} = \gamma_0 \prec \dots \prec \gamma_p$
with $\#G_{\gamma_j,\gamma_{j+1}} = 1$, $G_{\gamma_j} = \emptyset$ ($j < p$),
$\#G_{\gamma_p} = 1$, and $G_{\gamma_j,\gamma_m} = \emptyset$ ($j + 1 < m$), then $K_D$ satisfies
both neighbor OIP and piecewise OIP. -/
theorem oip_of_disjoint_chains {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D)
    (hchains : ∀ α : FaceCode k, α ≠ 0 → (interSet n D D α).Nonempty →
      ∃ (p : ℕ) (γ : Fin (p + 1) → FaceCode k),
        γ 0 = α ∧
        (∀ i j : Fin (p + 1), i < j → structReach n D D (γ i) (γ j)) ∧
        (∀ β : FaceCode k, structReachEq n D D α β ↔ ∃ j : Fin (p + 1), β = γ j) ∧
        (∀ j : Fin p, (edgeDigit n D D (γ j.castSucc) (γ j.succ)).card = 1 ∧
          interDigit n D D (γ j.castSucc) = ∅) ∧
        (interDigit n D D (γ (Fin.last p))).card = 1 ∧
        (∀ j m : Fin (p + 1), j.1 + 1 < m.1 → edgeDigit n D D (γ j) (γ m) = ∅)) :
    HasNeighborOIP n D ∧ HasPiecewiseOIP n D := by
  have hnoip : HasNeighborOIP n D := by
    rw [hasNeighborOIP_def]
    intro α hα
    by_cases hne : (interSet n D D α).Nonempty
    · obtain ⟨p, γ, h0, hchain, hverts, hstep, hlast, hnoshort⟩ := hchains α hα hne
      have hnc := interSet_ncard_eq_one_of_chain hn hD hD γ h0 hchain hverts hstep hlast hnoshort
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
      rw [hx]
      exact Set.subsingleton_singleton
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact Set.subsingleton_empty
  exact ⟨hnoip, hnoip.hasPiecewiseOIP hn hD⟩

private def pt1 (a : ℤ) : Fin 1 → ℤ := fun _ ↦ a

/-- Non-vacuity witness for `oip_of_disjoint_chains`: the middle-thirds Cantor set
($k = 1, n = 3, D = \{0, 2\}$) satisfies all hypotheses of `oip_of_disjoint_chains`. -/
theorem oip_of_disjoint_chains_witness :
    let D : Finset (Fin 1 → ℤ) := {fun _ : Fin 1 ↦ (0 : ℤ), fun _ : Fin 1 ↦ 2}
    IsDigitSet 3 D ∧ HasNeighborOIP 3 D ∧ HasPiecewiseOIP 3 D := by
  let D : Finset (Fin 1 → ℤ) := {pt1 0, pt1 2}
  have hD : IsDigitSet 3 D := by
    rw [isDigitSet_iff]
    intro d hd i
    fin_cases i
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> dsimp only [pt1] <;> omega
  have hchains : ∀ α : FaceCode 1, α ≠ 0 → (interSet 3 D D α).Nonempty →
      ∃ (p : ℕ) (γ : Fin (p + 1) → FaceCode 1),
        γ 0 = α ∧
        (∀ i j : Fin (p + 1), i < j → structReach 3 D D (γ i) (γ j)) ∧
        (∀ β : FaceCode 1, structReachEq 3 D D α β ↔ ∃ j : Fin (p + 1), β = γ j) ∧
        (∀ j : Fin p, (edgeDigit 3 D D (γ j.castSucc) (γ j.succ)).card = 1 ∧
          interDigit 3 D D (γ j.castSucc) = ∅) ∧
        (interDigit 3 D D (γ (Fin.last p))).card = 1 ∧
        (∀ j m : Fin (p + 1), j.1 + 1 < m.1 → edgeDigit 3 D D (γ j) (γ m) = ∅) := by
    intro α hα _
    have ha0 : α.val 0 ≠ 0 := by
      intro h0
      apply hα
      ext i
      fin_cases i
      exact h0
    have hmax : ∀ β : FaceCode 1, α ≤ β → β = α := by
      intro β hle
      ext i
      fin_cases i
      exact (FaceCode.le_iff.mp hle 0 ha0).symm
    have hnoreach : ∀ β : FaceCode 1, ¬ structReach 3 D D α β := by
      intro β h
      have hst := structReach_strict_le h
      exact hst.2 (hmax β hst.1).symm
    refine ⟨0, ![α], rfl, fun i j hij ↦ by omega, fun β ↦ ?_, fun j ↦ Fin.elim0 j, ?_,
      fun j m hjm ↦ by omega⟩
    · constructor
      · intro h
        rcases structReachEq_iff.mp h with rfl | hstrict
        · exact ⟨0, rfl⟩
        · exact False.elim (hnoreach β hstrict)
      · rintro ⟨j, rfl⟩
        fin_cases j
        exact structReachEq_refl _ _ _
    · rcases α.prop 0 with h | h | h
      · have hG : interDigit 3 D D α = {pt1 0} := by
          ext d
          rw [mem_interDigit_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hd1, hd2⟩
            simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
            rcases hd1 with rfl | rfl
            · rfl
            · have hcoord := hd2
              rcases hcoord with h0 | h0
              · have := congr_fun h0 0; simp [pt1, h] at this
              · have := congr_fun h0 0; simp [pt1, h] at this
          · rintro rfl
            refine ⟨by simp [D], ?_⟩
            have heq : pt1 0 - (((3 : ℕ) : ℤ) - 1) • α.val = pt1 2 := by
              ext i; fin_cases i; simp [pt1, h]
            rw [heq]
            simp [D]
        simp [hG]
      · exact absurd h ha0
      · have hG : interDigit 3 D D α = {pt1 2} := by
          ext d
          rw [mem_interDigit_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hd1, hd2⟩
            simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
            rcases hd1 with rfl | rfl
            · rcases hd2 with h0 | h0
              · have := congr_fun h0 0; simp [pt1, h] at this
              · have := congr_fun h0 0; simp [pt1, h] at this
            · rfl
          · rintro rfl
            refine ⟨by simp [D], ?_⟩
            have heq : pt1 2 - (((3 : ℕ) : ℤ) - 1) • α.val = pt1 0 := by
              ext i; fin_cases i; simp [pt1, h]
            rw [heq]
            simp [D]
        simp [hG]
  have ⟨hoip, hpoip⟩ := oip_of_disjoint_chains (by omega) hD hchains
  exact ⟨hD, hoip, hpoip⟩

/-! ### Counterexample to Literal Corollary 12.1 (OIP) -/

private def pt3 (a b c : ℤ) : Fin 3 → ℤ := fun i ↦ if i = 0 then a else if i = 1 then b else c

private lemma pt3_eq_iff {a b c a' b' c' : ℤ} :
    pt3 a b c = pt3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [pt3] using congr_fun h 0
    · simpa [pt3] using congr_fun h 1
    · simpa [pt3] using congr_fun h 2
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma eq_pt3 (v : Fin 3 → ℤ) : v = pt3 (v 0) (v 1) (v 2) := by
  ext i; fin_cases i <;> rfl

private lemma eq_pt3_iff {d : Fin 3 → ℤ} {a b c : ℤ} :
    d = pt3 a b c ↔ (d 0, d 1, d 2) = (a, b, c) := by
  rw [Prod.mk.injEq, Prod.mk.injEq, ← pt3_eq_iff, ← eq_pt3 d]

private def fc3 (a b c : ℤ) (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) (hc : c = -1 ∨ c = 0 ∨ c = 1) : FaceCode 3 :=
  ⟨fun i ↦ if i = 0 then a else if i = 1 then b else c,
   fun i ↦ by fin_cases i <;> simpa⟩

private lemma fc3_ext {α : FaceCode 3} {a b c : ℤ} {ha : a = -1 ∨ a = 0 ∨ a = 1}
    {hb : b = -1 ∨ b = 0 ∨ b = 1} {hc : c = -1 ∨ c = 0 ∨ c = 1}
    (h0 : α.val 0 = a) (h1 : α.val 1 = b) (h2 : α.val 2 = c) :
    α = fc3 a b c ha hb hc := by
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

private def c13L : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (2, 0, 0), (2, 2, 2)]

private def c13D : Finset (Fin 3 → ℤ) :=
  {pt3 0 0 1, pt3 0 0 2, pt3 0 1 0, pt3 0 2 0, pt3 2 0 0, pt3 2 2 2}

private lemma mem_c13D_iff {d : Fin 3 → ℤ} : d ∈ c13D ↔ (d 0, d 1, d 2) ∈ c13L := by
  rw [show d ∈ c13D ↔ pt3 (d 0) (d 1) (d 2) ∈ c13D by rw [← eq_pt3 d]]
  simp only [c13D, c13L, Finset.mem_insert, Finset.mem_singleton, pt3_eq_iff, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]

private lemma c13D_isDigitSet : IsDigitSet 3 c13D := by
  rw [isDigitSet_iff]
  intro d hd i
  rw [mem_c13D_iff] at hd
  have hall : c13L.all (fun p ↦
      decide ((0 ≤ p.1 ∧ p.1 < 3) ∧ (0 ≤ p.2.1 ∧ p.2.1 < 3) ∧
        (0 ≤ p.2.2 ∧ p.2.2 < 3))) = true := by decide
  have hb := of_decide_eq_true (List.all_eq_true.mp hall (d 0, d 1, d 2) hd)
  fin_cases i <;> [exact hb.1; exact hb.2.1; exact hb.2.2]

private lemma mem_c13_edge_iff {a0 a1 a2 b0 b1 b2 : ℤ} {L : List (ℤ × ℤ × ℤ)}
    (hL : c13L.filter (fun p ↦ decide
      ((p.1 - 3 * a0 + b0, p.2.1 - 3 * a1 + b1, p.2.2 - 3 * a2 + b2) ∈ c13L)) = L)
    {α β : FaceCode 3} (ha0 : α.val 0 = a0) (ha1 : α.val 1 = a1) (ha2 : α.val 2 = a2)
    (hb0 : β.val 0 = b0) (hb1 : β.val 1 = b1) (hb2 : β.val 2 = b2) {d : Fin 3 → ℤ} :
    d ∈ edgeDigit 3 c13D c13D α β ↔ (d 0, d 1, d 2) ∈ L := by
  rw [mem_edgeDigit_iff, mem_c13D_iff, mem_c13D_iff, ← hL, List.mem_filter]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha0, ha1, ha2, hb0, hb1,
    hb2, Nat.cast_ofNat, decide_eq_true_eq]

private lemma c13_F_max_empty {α : FaceCode 3} (hJ : faceIdx α = ∅) :
    interSet 3 c13D c13D α = ∅ := by
  have hall : ([-1, 1] : List ℤ).all (fun x0 ↦ ([-1, 1] : List ℤ).all (fun x1 ↦
      ([-1, 1] : List ℤ).all (fun x2 ↦ decide (c13L.filter (fun p ↦ decide
        ((p.1 - 3 * x0 + x0, p.2.1 - 3 * x1 + x1, p.2.2 - 3 * x2 + x2) ∈ c13L)) = [])))) =
      true := by decide
  have h0_ne : α.val 0 ≠ 0 := fun h ↦ Finset.notMem_empty 0 (hJ ▸ mem_faceIdx_iff.mpr h)
  have h1_ne : α.val 1 ≠ 0 := fun h ↦ Finset.notMem_empty 1 (hJ ▸ mem_faceIdx_iff.mpr h)
  have h2_ne : α.val 2 ≠ 0 := fun h ↦ Finset.notMem_empty 2 (hJ ▸ mem_faceIdx_iff.mpr h)
  have h0m : α.val 0 ∈ ([-1, 1] : List ℤ) := by
    rcases α.prop 0 with h | h | h
    · simp [h]
    · exact absurd h h0_ne
    · simp [h]
  have h1m : α.val 1 ∈ ([-1, 1] : List ℤ) := by
    rcases α.prop 1 with h | h | h
    · simp [h]
    · exact absurd h h1_ne
    · simp [h]
  have h2m : α.val 2 ∈ ([-1, 1] : List ℤ) := by
    rcases α.prop 2 with h | h | h
    · simp [h]
    · exact absurd h h2_ne
    · simp [h]
  have hL : c13L.filter (fun p ↦ decide ((p.1 - 3 * α.val 0 + α.val 0,
      p.2.1 - 3 * α.val 1 + α.val 1, p.2.2 - 3 * α.val 2 + α.val 2) ∈ c13L)) = [] :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall
      (α.val 0) h0m) (α.val 1) h1m) (α.val 2) h2m)
  have hG_emp : interDigit 3 c13D c13D α = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [interDigit_def, mem_c13_edge_iff hL rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  have hmax : ¬ ∃ β : FaceCode 3, structReach 3 c13D c13D α β := by
    rintro ⟨β, hβ⟩
    have hst := structReach_strict_le hβ
    exact hst.2 ((FaceCode.isMax_iff_faceIdx_empty α).mpr hJ β hst.1).symm
  rw [interSet_eq_fractalCube_of_maximal (by omega) c13D_isDigitSet c13D_isDigitSet hmax,
    hG_emp, fractalCube_empty]

private lemma c13_F_weight2_subsingleton {α : FaceCode 3} (hw : faceWeight α = 2) :
    (interSet 3 c13D c13D α).Subsingleton := by
  have hmax : ¬ ∃ β : FaceCode 3, structReach 3 c13D c13D α β := by
    rintro ⟨β, hβ⟩
    have hst := structReach_strict_le hβ
    have hlt := faceWeight_lt_of_strict_le hst.1 hst.2
    have hcard := card_faceIdx_add_faceWeight β
    have hJ : faceIdx β = ∅ := by
      have : (faceIdx β).card = 0 := by omega
      exact Finset.card_eq_zero.mp this
    have hemp := c13_F_max_empty hJ
    have hne := structReach_nonempty_end hβ
    rw [hemp] at hne
    exact absurd hne (not_nonempty_iff_eq_empty.mpr rfl)
  rw [interSet_eq_fractalCube_of_maximal (by omega) c13D_isDigitSet c13D_isDigitSet hmax]
  have hall : ([-1, 0, 1] : List ℤ).all (fun x0 ↦ ([-1, 0, 1] : List ℤ).all (fun x1 ↦
      ([-1, 0, 1] : List ℤ).all (fun x2 ↦ decide ((c13L.filter (fun p ↦ decide
        ((p.1 - 3 * x0 + x0, p.2.1 - 3 * x1 + x1, p.2.2 - 3 * x2 + x2) ∈ c13L))).length ≤ 1 ∨
        (if x0 = 0 then 0 else 1) + (if x1 = 0 then 0 else 1) +
          (if x2 = 0 then 0 else 1) ≠ (2 : ℕ))))) = true := by decide
  have hm0 : α.val 0 ∈ ([-1, 0, 1] : List ℤ) := by
    rcases α.prop 0 with h | h | h <;> simp [h]
  have hm1 : α.val 1 ∈ ([-1, 0, 1] : List ℤ) := by
    rcases α.prop 1 with h | h | h <;> simp [h]
  have hm2 : α.val 2 ∈ ([-1, 0, 1] : List ℤ) := by
    rcases α.prop 2 with h | h | h <;> simp [h]
  have hdec := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    hall (α.val 0) hm0) (α.val 1) hm1) (α.val 2) hm2)
  have hw_sum : (if α.val 0 = 0 then 0 else 1) + (if α.val 1 = 0 then 0 else 1) +
      (if α.val 2 = 0 then 0 else 1) = (2 : ℕ) := by
    have h2 := faceWeight_eq_sum_natAbs α
    rw [hw, Fin.sum_univ_three] at h2
    have hterm : ∀ i : Fin 3, (α.val i).natAbs = if α.val i = 0 then 0 else 1 := by
      intro i; rcases α.prop i with h | h | h <;> simp [h]
    rw [hterm 0, hterm 1, hterm 2] at h2
    omega
  have hlen : (c13L.filter (fun p ↦ decide ((p.1 - 3 * α.val 0 + α.val 0,
      p.2.1 - 3 * α.val 1 + α.val 1, p.2.2 - 3 * α.val 2 + α.val 2) ∈ c13L))).length ≤ 1 :=
    hdec.resolve_right (fun hne ↦ hne hw_sum)
  have hG_sub : (interDigit 3 c13D c13D α : Set (Fin 3 → ℤ)).Subsingleton := by
    intro d₁ hd₁ d₂ hd₂
    rw [Finset.mem_coe, interDigit_def, mem_c13_edge_iff rfl rfl rfl rfl rfl rfl rfl] at hd₁ hd₂
    have heq_t : (d₁ 0, d₁ 1, d₁ 2) = (d₂ 0, d₂ 1, d₂ 2) := by
      let L := c13L.filter (fun p ↦ decide ((p.1 - 3 * α.val 0 + α.val 0,
        p.2.1 - 3 * α.val 1 + α.val 1, p.2.2 - 3 * α.val 2 + α.val 2) ∈ c13L))
      cases hL : L with
      | nil => simp [L, hL] at hd₁
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [L, hL, List.mem_cons, List.not_mem_nil, or_false] at hd₁ hd₂
          exact hd₁.trans hd₂.symm
        | cons b rest' =>
          have hlen' : (a :: b :: rest').length ≤ 1 := hL ▸ hlen
          simp at hlen'
    ext i
    have h0 := congr_arg Prod.fst heq_t
    have h1 := congr_arg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) heq_t
    have h2 := congr_arg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) heq_t
    fin_cases i <;> [exact h0; exact h1; exact h2]
  have hcard : (interDigit 3 c13D c13D α).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ hG_sub ha hb
  rcases Nat.eq_zero_or_pos (interDigit 3 c13D c13D α).card with h0 | hpos
  · have hemp : interDigit 3 c13D c13D α = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp, fractalCube_empty]
    exact Set.subsingleton_empty
  · have h1 : (interDigit 3 c13D c13D α).card = 1 := by omega
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
    rw [hg, fractalCube_singleton (by omega)]
    exact Set.subsingleton_singleton

private def fc100_3 : FaceCode 3 := fc3 1 0 0 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  (Or.inr (Or.inl rfl))
private def fc010_3 : FaceCode 3 := fc3 0 1 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  (Or.inr (Or.inl rfl))
private def fc001_3 : FaceCode 3 := fc3 0 0 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  (Or.inr (Or.inr rfl))
private def fc110_3 : FaceCode 3 := fc3 1 1 0 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
  (Or.inr (Or.inl rfl))
private def fc1M10_3 : FaceCode 3 := fc3 1 (-1) 0 (Or.inr (Or.inr rfl)) (Or.inl rfl)
  (Or.inr (Or.inl rfl))
private def fc101_3 : FaceCode 3 := fc3 1 0 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  (Or.inr (Or.inr rfl))
private def fc10M1_3 : FaceCode 3 := fc3 1 0 (-1) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  (Or.inl rfl)
private def fcM110_3 : FaceCode 3 := fc3 (-1) 1 0 (Or.inl rfl) (Or.inr (Or.inr rfl))
  (Or.inr (Or.inl rfl))
private def fc011_3 : FaceCode 3 := fc3 0 1 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  (Or.inr (Or.inr rfl))
private def fc01M1_3 : FaceCode 3 := fc3 0 1 (-1) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  (Or.inl rfl)
private def fcM101_3 : FaceCode 3 := fc3 (-1) 0 1 (Or.inl rfl) (Or.inr (Or.inl rfl))
  (Or.inr (Or.inr rfl))
private def fc0M11_3 : FaceCode 3 := fc3 0 (-1) 1 (Or.inr (Or.inl rfl)) (Or.inl rfl)
  (Or.inr (Or.inr rfl))

private lemma c13_F_weight2_111 {α : FaceCode 3} (hw : faceWeight α = 2)
    (hG : interDigit 3 c13D c13D α = {pt3 2 2 2}) :
    interSet 3 c13D c13D α = {WithLp.toLp 2 ![1, 1, 1]} := by
  have hmax : ¬ ∃ β : FaceCode 3, structReach 3 c13D c13D α β := by
    rintro ⟨β, hβ⟩
    have hst := structReach_strict_le hβ
    have hlt := faceWeight_lt_of_strict_le hst.1 hst.2
    have hcard := card_faceIdx_add_faceWeight β
    have hJ : faceIdx β = ∅ := Finset.card_eq_zero.mp (by omega)
    have hne := structReach_nonempty_end hβ
    rw [c13_F_max_empty hJ] at hne
    exact absurd hne (not_nonempty_iff_eq_empty.mpr rfl)
  rw [interSet_eq_fractalCube_of_maximal (by omega) c13D_isDigitSet c13D_isDigitSet hmax, hG,
    fractalCube_singleton (by omega)]
  congr 1; ext i; fin_cases i <;> simp [pt3] <;> norm_num

private lemma c13_F_110 : interSet 3 c13D c13D fc110_3 = {WithLp.toLp 2 ![1, 1, 1]} := by
  refine c13_F_weight2_111 (by simp [faceWeight_eq_sum_natAbs, Fin.sum_univ_three, fc110_3, fc3]) ?_
  ext d
  rw [interDigit_def, mem_c13_edge_iff (a0 := 1) (a1 := 1) (a2 := 0) (b0 := 1) (b1 := 1) (b2 := 0)
    (L := [(2, 2, 2)]) (by decide) rfl rfl rfl rfl rfl rfl]
  simp [eq_pt3_iff]

private lemma c13_F_101 : interSet 3 c13D c13D fc101_3 = {WithLp.toLp 2 ![1, 1, 1]} := by
  refine c13_F_weight2_111 (by simp [faceWeight_eq_sum_natAbs, Fin.sum_univ_three, fc101_3, fc3]) ?_
  ext d
  rw [interDigit_def, mem_c13_edge_iff (a0 := 1) (a1 := 0) (a2 := 1) (b0 := 1) (b1 := 0) (b2 := 1)
    (L := [(2, 2, 2)]) (by decide) rfl rfl rfl rfl rfl rfl]
  simp [eq_pt3_iff]

private lemma c13_F_011 : interSet 3 c13D c13D fc011_3 = {WithLp.toLp 2 ![1, 1, 1]} := by
  refine c13_F_weight2_111 (by simp [faceWeight_eq_sum_natAbs, Fin.sum_univ_three, fc011_3, fc3]) ?_
  ext d
  rw [interDigit_def, mem_c13_edge_iff (a0 := 0) (a1 := 1) (a2 := 1) (b0 := 0) (b1 := 1) (b2 := 1)
    (L := [(2, 2, 2)]) (by decide) rfl rfl rfl rfl rfl rfl]
  simp [eq_pt3_iff]

private lemma c13_F_100 :
    interSet 3 c13D c13D fc100_3 = {digitSim 3 (pt3 2 0 0) (WithLp.toLp 2 ![1, 1, 1])} := by
  have hG : interDigit 3 c13D c13D fc100_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [interDigit_def, mem_c13_edge_iff (a0 := 1) (a1 := 0) (a2 := 0) (b0 := 1) (b1 := 0)
      (b2 := 0) (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  have he1 : edgeDigit 3 c13D c13D fc100_3 fc110_3 = {pt3 2 0 0} := by
    ext d
    rw [mem_c13_edge_iff (a0 := 1) (a1 := 0) (a2 := 0) (b0 := 1) (b1 := 1) (b2 := 0)
      (L := [(2, 0, 0)]) (by decide) rfl rfl rfl rfl rfl rfl]
    simp [eq_pt3_iff]
  have he2 : edgeDigit 3 c13D c13D fc100_3 fc101_3 = {pt3 2 0 0} := by
    ext d
    rw [mem_c13_edge_iff (a0 := 1) (a1 := 0) (a2 := 0) (b0 := 1) (b1 := 0) (b2 := 1)
      (L := [(2, 0, 0)]) (by decide) rfl rfl rfl rfl rfl rfl]
    simp [eq_pt3_iff]
  have he3 : edgeDigit 3 c13D c13D fc100_3 fc1M10_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_c13_edge_iff (a0 := 1) (a1 := 0) (a2 := 0) (b0 := 1) (b1 := -1) (b2 := 0)
      (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  have he4 : edgeDigit 3 c13D c13D fc100_3 fc10M1_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_c13_edge_iff (a0 := 1) (a1 := 0) (a2 := 0) (b0 := 1) (b1 := 0) (b2 := -1)
      (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  rw [interSet_eq_biUnion_structOp (by omega) c13D_isDigitSet c13D_isDigitSet fc100_3]
  ext x
  simp only [mem_iUnion, exists_prop, structOp_apply, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨β, hle, g, hg, y, hy, rfl⟩
    rcases eq_or_ne fc100_3 β with rfl | hne
    · rw [← interDigit_def, hG] at hg; exact absurd hg (Finset.notMem_empty _)
    · have h0 : β.val 0 = 1 := (FaceCode.le_iff.mp hle 0 (by simp [fc100_3, fc3])).symm
      rcases β.prop 1 with h1 | h1 | h1 <;> rcases β.prop 2 with h2 | h2 | h2
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
      · have hβ : β = fc1M10_3 := fc3_ext h0 h1 h2
        rw [hβ, he3] at hg; exact absurd hg (Finset.notMem_empty _)
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
      · have hβ : β = fc10M1_3 := fc3_ext h0 h1 h2
        rw [hβ, he4] at hg; exact absurd hg (Finset.notMem_empty _)
      · exact absurd (fc3_ext (ha := Or.inr (Or.inr rfl)) (hb := Or.inr (Or.inl rfl))
          (hc := Or.inr (Or.inl rfl)) h0 h1 h2).symm hne
      · have hβ : β = fc101_3 := fc3_ext h0 h1 h2
        rw [hβ, he2, Finset.mem_singleton] at hg
        rw [hβ, c13_F_101, mem_singleton_iff] at hy
        subst hg; subst hy; rfl
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
      · have hβ : β = fc110_3 := fc3_ext h0 h1 h2
        rw [hβ, he1, Finset.mem_singleton] at hg
        rw [hβ, c13_F_110, mem_singleton_iff] at hy
        subst hg; subst hy; rfl
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
  · rintro rfl
    refine ⟨fc110_3, by rw [FaceCode.le_iff]; intro i hi; fin_cases i <;>
      simp_all [fc100_3, fc110_3, fc3], pt3 2 0 0, by rw [he1]; simp,
      WithLp.toLp 2 ![1, 1, 1], by rw [c13_F_110]; simp, rfl⟩

private lemma c13_F_010 :
    interSet 3 c13D c13D fc010_3 = {digitSim 3 (pt3 0 2 0) (WithLp.toLp 2 ![1, 1, 1])} := by
  have hG : interDigit 3 c13D c13D fc010_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [interDigit_def, mem_c13_edge_iff (a0 := 0) (a1 := 1) (a2 := 0) (b0 := 0) (b1 := 1)
      (b2 := 0) (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  have he1 : edgeDigit 3 c13D c13D fc010_3 fc011_3 = {pt3 0 2 0} := by
    ext d
    rw [mem_c13_edge_iff (a0 := 0) (a1 := 1) (a2 := 0) (b0 := 0) (b1 := 1) (b2 := 1)
      (L := [(0, 2, 0)]) (by decide) rfl rfl rfl rfl rfl rfl]
    simp [eq_pt3_iff]
  have he2 : edgeDigit 3 c13D c13D fc010_3 fc110_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_c13_edge_iff (a0 := 0) (a1 := 1) (a2 := 0) (b0 := 1) (b1 := 1) (b2 := 0)
      (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  have he3 : edgeDigit 3 c13D c13D fc010_3 fcM110_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_c13_edge_iff (a0 := 0) (a1 := 1) (a2 := 0) (b0 := -1) (b1 := 1) (b2 := 0)
      (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  have he4 : edgeDigit 3 c13D c13D fc010_3 fc01M1_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_c13_edge_iff (a0 := 0) (a1 := 1) (a2 := 0) (b0 := 0) (b1 := 1) (b2 := -1)
      (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  rw [interSet_eq_biUnion_structOp (by omega) c13D_isDigitSet c13D_isDigitSet fc010_3]
  ext x
  simp only [mem_iUnion, exists_prop, structOp_apply, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨β, hle, g, hg, y, hy, rfl⟩
    rcases eq_or_ne fc010_3 β with rfl | hne
    · rw [← interDigit_def, hG] at hg; exact absurd hg (Finset.notMem_empty _)
    · have h1 : β.val 1 = 1 := (FaceCode.le_iff.mp hle 1 (by simp [fc010_3, fc3])).symm
      rcases β.prop 0 with h0 | h0 | h0 <;> rcases β.prop 2 with h2 | h2 | h2
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
      · have hβ : β = fcM110_3 := fc3_ext h0 h1 h2
        rw [hβ, he3] at hg; exact absurd hg (Finset.notMem_empty _)
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
      · have hβ : β = fc01M1_3 := fc3_ext h0 h1 h2
        rw [hβ, he4] at hg; exact absurd hg (Finset.notMem_empty _)
      · exact absurd (fc3_ext (ha := Or.inr (Or.inl rfl)) (hb := Or.inr (Or.inr rfl))
          (hc := Or.inr (Or.inl rfl)) h0 h1 h2).symm hne
      · have hβ : β = fc011_3 := fc3_ext h0 h1 h2
        rw [hβ, he1, Finset.mem_singleton] at hg
        rw [hβ, c13_F_011, mem_singleton_iff] at hy
        subst hg; subst hy; rfl
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
      · have hβ : β = fc110_3 := fc3_ext h0 h1 h2
        rw [hβ, he2] at hg; exact absurd hg (Finset.notMem_empty _)
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
  · rintro rfl
    refine ⟨fc011_3, by rw [FaceCode.le_iff]; intro i hi; fin_cases i <;>
      simp_all [fc010_3, fc011_3, fc3], pt3 0 2 0, by rw [he1]; simp,
      WithLp.toLp 2 ![1, 1, 1], by rw [c13_F_011]; simp, rfl⟩

private lemma c13_F_001 :
    interSet 3 c13D c13D fc001_3 = {digitSim 3 (pt3 0 0 2) (WithLp.toLp 2 ![1, 1, 1])} := by
  have hG : interDigit 3 c13D c13D fc001_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [interDigit_def, mem_c13_edge_iff (a0 := 0) (a1 := 0) (a2 := 1) (b0 := 0) (b1 := 0)
      (b2 := 1) (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  have he1 : edgeDigit 3 c13D c13D fc001_3 fc011_3 = {pt3 0 0 2} := by
    ext d
    rw [mem_c13_edge_iff (a0 := 0) (a1 := 0) (a2 := 1) (b0 := 0) (b1 := 1) (b2 := 1)
      (L := [(0, 0, 2)]) (by decide) rfl rfl rfl rfl rfl rfl]
    simp [eq_pt3_iff]
  have he2 : edgeDigit 3 c13D c13D fc001_3 fc101_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_c13_edge_iff (a0 := 0) (a1 := 0) (a2 := 1) (b0 := 1) (b1 := 0) (b2 := 1)
      (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  have he3 : edgeDigit 3 c13D c13D fc001_3 fcM101_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_c13_edge_iff (a0 := 0) (a1 := 0) (a2 := 1) (b0 := -1) (b1 := 0) (b2 := 1)
      (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  have he4 : edgeDigit 3 c13D c13D fc001_3 fc0M11_3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_c13_edge_iff (a0 := 0) (a1 := 0) (a2 := 1) (b0 := 0) (b1 := -1) (b2 := 1)
      (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd
    simp at hd
  rw [interSet_eq_biUnion_structOp (by omega) c13D_isDigitSet c13D_isDigitSet fc001_3]
  ext x
  simp only [mem_iUnion, exists_prop, structOp_apply, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨β, hle, g, hg, y, hy, rfl⟩
    rcases eq_or_ne fc001_3 β with rfl | hne
    · rw [← interDigit_def, hG] at hg; exact absurd hg (Finset.notMem_empty _)
    · have h2 : β.val 2 = 1 := (FaceCode.le_iff.mp hle 2 (by simp [fc001_3, fc3])).symm
      rcases β.prop 0 with h0 | h0 | h0 <;> rcases β.prop 1 with h1 | h1 | h1
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
      · have hβ : β = fcM101_3 := fc3_ext h0 h1 h2
        rw [hβ, he3] at hg; exact absurd hg (Finset.notMem_empty _)
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
      · have hβ : β = fc0M11_3 := fc3_ext h0 h1 h2
        rw [hβ, he4] at hg; exact absurd hg (Finset.notMem_empty _)
      · exact absurd (fc3_ext (ha := Or.inr (Or.inl rfl)) (hb := Or.inr (Or.inl rfl))
          (hc := Or.inr (Or.inr rfl)) h0 h1 h2).symm hne
      · have hβ : β = fc011_3 := fc3_ext h0 h1 h2
        rw [hβ, he1, Finset.mem_singleton] at hg
        rw [hβ, c13_F_011, mem_singleton_iff] at hy
        subst hg; subst hy; rfl
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
      · have hβ : β = fc101_3 := fc3_ext h0 h1 h2
        rw [hβ, he2] at hg; exact absurd hg (Finset.notMem_empty _)
      · rw [c13_F_max_empty (by ext i; fin_cases i <;> simp [h0, h1, h2])] at hy
        exact absurd hy (notMem_empty _)
  · rintro rfl
    refine ⟨fc011_3, by rw [FaceCode.le_iff]; intro i hi; fin_cases i <;>
      simp_all [fc001_3, fc011_3, fc3], pt3 0 0 2, by rw [he1]; simp,
      WithLp.toLp 2 ![1, 1, 1], by rw [c13_F_011]; simp, rfl⟩

/-- Counterexample to literal Corollary 12.1 (`230823.tex:679-680`): for $k = 3$, $n = 3$,
and $D = \{(0,0,1),(0,0,2),(0,1,0),(0,2,0),(2,0,0),(2,2,2)\}$, the fractal $3$-cube $K_D$
satisfies both `HasNeighborOIP` and `HasPiecewiseOIP`, yet $\Gamma_\Sigma$ is neither rooted at
$0$ (since $(1,0,0)$ is nonempty and unreachable from $0$) nor a union of vertex-distinct chains
(since $0 \prec (0,1,0) \prec (0,1,1)$ and $0 \prec (0,0,1) \prec (0,1,1)$ merge at
$(0,1,1)$). -/
theorem cor13_1_oip_counterexample :
    ∃ (k n : ℕ) (_ : 2 ≤ n) (D : Finset (Fin k → ℤ)) (_ : IsDigitSet n D),
      HasNeighborOIP n D ∧ HasPiecewiseOIP n D ∧
      ∃ α₁ α₂ α₃ α₄ : FaceCode k,
        α₁ ≠ 0 ∧ (interSet n D D α₁).Nonempty ∧ ¬ structReach n D D 0 α₁ ∧
        structReach n D D 0 α₂ ∧ structReach n D D 0 α₃ ∧
        structReach n D D α₂ α₄ ∧ structReach n D D α₃ α₄ ∧
        ¬ structReachEq n D D α₂ α₃ ∧ ¬ structReachEq n D D α₃ α₂ := by
  have hoip : HasNeighborOIP 3 c13D := by
    rw [hasNeighborOIP_def]
    intro α hα
    have hw_le : faceWeight α ≤ 3 := by
      have := card_faceIdx_add_faceWeight α; omega
    have hw_pos : 1 ≤ faceWeight α := by
      by_contra hw0
      have h0 : faceWeight α = 0 := by omega
      apply hα
      ext i
      have h2 := faceWeight_eq_sum_natAbs α
      rw [h0, Fin.sum_univ_three] at h2
      have h00 : α.val 0 = 0 := Int.natAbs_eq_zero.mp (by omega)
      have h01 : α.val 1 = 0 := Int.natAbs_eq_zero.mp (by omega)
      have h02 : α.val 2 = 0 := Int.natAbs_eq_zero.mp (by omega)
      fin_cases i <;> simp [h00, h01, h02]
    rcases Nat.lt_or_eq_of_le hw_le with hlt | h3
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | h2
      · have hw1 : faceWeight α = 1 := by omega
        have hpos_one : α = fc100_3 ∨ α = fc010_3 ∨ α = fc001_3 ∨
            α = -fc100_3 ∨ α = -fc010_3 ∨ α = -fc001_3 := by
          have h2 := faceWeight_eq_sum_natAbs α
          rw [hw1, Fin.sum_univ_three] at h2
          rcases α.prop 0 with h0 | h0 | h0 <;> rcases α.prop 1 with h1 | h1 | h1 <;>
            rcases α.prop 2 with h2' | h2' | h2'
          all_goals try (exfalso; rw [h0, h1, h2'] at h2; exact absurd h2 (by decide))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by
              ext i; fin_cases i <;> simp [h0, h1, h2', fc100_3, fc3]))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
              ext i; fin_cases i <;> simp [h0, h1, h2', fc010_3, fc3])))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
              ext i; fin_cases i <;> simp [h0, h1, h2', fc001_3, fc3])))))
          · exact Or.inr (Or.inr (Or.inl (by
              ext i; fin_cases i <;> simp [h0, h1, h2', fc001_3, fc3])))
          · exact Or.inr (Or.inl (by
              ext i; fin_cases i <;> simp [h0, h1, h2', fc010_3, fc3]))
          · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2', fc100_3, fc3])
        rcases hpos_one with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [c13_F_100]; exact Set.subsingleton_singleton
        · rw [c13_F_010]; exact Set.subsingleton_singleton
        · rw [c13_F_001]; exact Set.subsingleton_singleton
        · rw [interSet_self_neg, c13_F_100, image_singleton]; exact Set.subsingleton_singleton
        · rw [interSet_self_neg, c13_F_010, image_singleton]; exact Set.subsingleton_singleton
        · rw [interSet_self_neg, c13_F_001, image_singleton]; exact Set.subsingleton_singleton
      · exact c13_F_weight2_subsingleton h2
    · have hJ : faceIdx α = ∅ := by
        have := card_faceIdx_add_faceWeight α
        exact Finset.card_eq_zero.mp (by omega)
      rw [c13_F_max_empty hJ]
      exact Set.subsingleton_empty
  have hF100_ne : (interSet 3 c13D c13D fc100_3).Nonempty := by
    rw [c13_F_100]; exact ⟨_, rfl⟩
  have hF010_ne : (interSet 3 c13D c13D fc010_3).Nonempty := by
    rw [c13_F_010]; exact ⟨_, rfl⟩
  have hF001_ne : (interSet 3 c13D c13D fc001_3).Nonempty := by
    rw [c13_F_001]; exact ⟨_, rfl⟩
  have hF011_ne : (interSet 3 c13D c13D fc011_3).Nonempty := by
    rw [c13_F_011]; exact ⟨_, rfl⟩
  have hno_0_100 : ¬ structReach 3 c13D c13D 0 fc100_3 := by
    intro hreach
    obtain ⟨p, hp, γ, h0, hlast, hstep⟩ := structReach_exists_chain hreach
    have hlt_w : ∀ j : Fin (p + 1), j.1 ≤ faceWeight (γ j) := by
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        let j' : Fin p := ⟨j.1, j.isLt⟩
        have hlt := faceWeight_lt_of_strict_le (structEdge_iff.mp (hstep j').2).1 (hstep j').1
        change j.1 + 1 ≤ faceWeight (γ j'.succ)
        change j.1 ≤ faceWeight (γ j'.castSucc) at ih
        omega
    have hpw : p ≤ 1 := by
      have h1 := hlt_w (Fin.last p)
      rw [hlast] at h1
      simp only [Fin.val_last] at h1
      have hw1 : faceWeight fc100_3 = 1 := by
        simp [faceWeight_eq_sum_natAbs, Fin.sum_univ_three, fc100_3, fc3]
      omega
    have hp1 : p = 1 := by omega
    subst hp1
    let j0 : Fin 1 := 0
    have hedge := (hstep j0).2
    have h0' : γ j0.castSucc = 0 := h0
    have h1' : γ j0.succ = fc100_3 := hlast
    rw [h0', h1'] at hedge
    obtain ⟨d, hd⟩ := (structEdge_iff.mp hedge).2.1
    have he0 : edgeDigit 3 c13D c13D 0 fc100_3 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d' hd'
      rw [mem_c13_edge_iff (a0 := 0) (a1 := 0) (a2 := 0) (b0 := 1) (b1 := 0) (b2 := 0)
        (L := []) (by decide) rfl rfl rfl rfl rfl rfl] at hd'
      simp at hd'
    rw [he0] at hd
    exact Finset.notMem_empty d hd
  have hr_0_010 : structReach 3 c13D c13D 0 fc010_3 := by
    refine structReach_single (fun h ↦ ?_) (structEdge_iff.mpr ⟨FaceCode.zero_le _, ?_, hF010_ne⟩)
    · have := congr_arg (fun c : FaceCode 3 ↦ c.val 1) h
      norm_num [fc010_3, fc3] at this
    · refine ⟨pt3 0 1 0, ?_⟩
      rw [mem_c13_edge_iff (a0 := 0) (a1 := 0) (a2 := 0) (b0 := 0) (b1 := 1) (b2 := 0)
        (L := [(0, 1, 0)]) (by decide) rfl rfl rfl rfl rfl rfl]
      simp [pt3]
  have hr_0_001 : structReach 3 c13D c13D 0 fc001_3 := by
    refine structReach_single (fun h ↦ ?_) (structEdge_iff.mpr ⟨FaceCode.zero_le _, ?_, hF001_ne⟩)
    · have := congr_arg (fun c : FaceCode 3 ↦ c.val 2) h
      norm_num [fc001_3, fc3] at this
    · refine ⟨pt3 0 0 1, ?_⟩
      rw [mem_c13_edge_iff (a0 := 0) (a1 := 0) (a2 := 0) (b0 := 0) (b1 := 0) (b2 := 1)
        (L := [(0, 0, 1)]) (by decide) rfl rfl rfl rfl rfl rfl]
      simp [pt3]
  have hr_010_011 : structReach 3 c13D c13D fc010_3 fc011_3 := by
    refine structReach_single (fun h ↦ ?_) (structEdge_iff.mpr ⟨?_, ?_, hF011_ne⟩)
    · have := congr_arg (fun c : FaceCode 3 ↦ c.val 2) h
      norm_num [fc010_3, fc011_3, fc3] at this
    · rw [FaceCode.le_iff]; intro i hi; fin_cases i <;> simp_all [fc010_3, fc011_3, fc3]
    · refine ⟨pt3 0 2 0, ?_⟩
      rw [mem_c13_edge_iff (a0 := 0) (a1 := 1) (a2 := 0) (b0 := 0) (b1 := 1) (b2 := 1)
        (L := [(0, 2, 0)]) (by decide) rfl rfl rfl rfl rfl rfl]
      simp [pt3]
  have hr_001_011 : structReach 3 c13D c13D fc001_3 fc011_3 := by
    refine structReach_single (fun h ↦ ?_) (structEdge_iff.mpr ⟨?_, ?_, hF011_ne⟩)
    · have := congr_arg (fun c : FaceCode 3 ↦ c.val 1) h
      norm_num [fc001_3, fc011_3, fc3] at this
    · rw [FaceCode.le_iff]; intro i hi; fin_cases i <;> simp_all [fc001_3, fc011_3, fc3]
    · refine ⟨pt3 0 0 2, ?_⟩
      rw [mem_c13_edge_iff (a0 := 0) (a1 := 0) (a2 := 1) (b0 := 0) (b1 := 1) (b2 := 1)
        (L := [(0, 0, 2)]) (by decide) rfl rfl rfl rfl rfl rfl]
      simp [pt3]
  have hncmp1 : ¬ structReachEq 3 c13D c13D fc010_3 fc001_3 := by
    intro h
    have h1 := FaceCode.le_iff.mp (structReachEq_le h) 1 (by simp [fc010_3, fc3])
    norm_num [fc010_3, fc001_3, fc3] at h1
  have hncmp2 : ¬ structReachEq 3 c13D c13D fc001_3 fc010_3 := by
    intro h
    have h2 := FaceCode.le_iff.mp (structReachEq_le h) 2 (by simp [fc001_3, fc3])
    norm_num [fc001_3, fc010_3, fc3] at h2
  have h100_ne0 : fc100_3 ≠ 0 := by
    intro h
    have := congr_arg (fun c : FaceCode 3 ↦ c.val 0) h
    norm_num [fc100_3, fc3] at this
  exact ⟨3, 3, by omega, c13D, c13D_isDigitSet, hoip, hoip.hasPiecewiseOIP (by omega)
    c13D_isDigitSet, fc100_3, fc010_3, fc001_3, fc011_3, h100_ne0, hF100_ne, hno_0_100, hr_0_010,
    hr_0_001, hr_010_011, hr_001_011, hncmp1, hncmp2⟩

/-! ### Repaired Corollary 12.2: Neighbor FIP Characterization and Counterexamples -/

/-- Repaired Corollary 12.2 (`230823.tex:682`): a fractal cube $K_D$ ($n \ge 2$) satisfies
`HasNeighborFIP` if and only if every nonempty nonzero vertex $\bm{\alpha} \in V_\Sigma \setminus
\{0\}$ satisfies $\#G_{\bm{\alpha}} = 1$ when maximal in $\Gamma_\Sigma$ and $G_{\bm{\alpha}} =
\emptyset$ when non-maximal in $\Gamma_\Sigma$. -/
theorem hasNeighborFIP_iff {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) :
    HasNeighborFIP n D ↔
      ∀ α : FaceCode k, α ≠ 0 → (interSet n D D α).Nonempty →
        ((¬ ∃ β : FaceCode k, structReach n D D α β) → (interDigit n D D α).card = 1) ∧
        ((∃ β : FaceCode k, structReach n D D α β) → interDigit n D D α = ∅) := by
  constructor
  · intro hFIP α hα hα_ne
    have hfin : (interSet n D D α).Finite := hFIP α hα
    have hle_one : ∀ β : FaceCode k, structReachEq n D D α β →
        (interDigit n D D β).card ≤ 1 := by
      intro β hαβ
      by_contra hgt
      have hcard : 1 < (interDigit n D D β).card := by omega
      exact interSet_uncountable_of_two_le hn hD hD hαβ hcard hfin.countable
    refine ⟨fun hmax ↦ ?_, fun ⟨β, hαβ⟩ ↦ ?_⟩
    · have hle := hle_one α (structReachEq_refl _ _ _)
      have hne_G : interDigit n D D α ≠ ∅ := by
        intro hemp
        have hF := interSet_eq_fractalCube_of_maximal hn hD hD hmax
        rw [hemp, fractalCube_empty] at hF
        exact absurd hα_ne (not_nonempty_iff_eq_empty.mpr hF)
      have hpos : 0 < (interDigit n D D α).card := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hne_G)
      omega
    · by_contra hG_ne
      have hleα := hle_one α (structReachEq_refl _ _ _)
      have hposα : 0 < (interDigit n D D α).card := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hG_ne)
      have hGα_1 : (interDigit n D D α).card = 1 := by omega
      have hnu : 1 ≤ nuDeg n D D β :=
        one_le_nuDeg_of_nonempty hn hD hD (structReach_nonempty_end hαβ)
      obtain ⟨γ, hβγ, hGγ⟩ := exists_reachEq_card_eq_nuDeg n D D β
      have hαγ : structReach n D D α γ := structReach_of_reach_of_reachEq hαβ hβγ
      have hleγ := hle_one γ (structReachEq_of_reach hαγ)
      have hGγ_1 : (interDigit n D D γ).card = 1 := by omega
      have htop := interSet_hausdorffMeasure_eq_top_of_reach hn hD hD hαγ le_rfl hGα_1 hGγ_1
      have hs0 : Real.log ((1 : ℕ) : ℝ) / Real.log (n : ℝ) = 0 := by simp
      rw [hs0] at htop
      have hsub : interSet n D D α =
          ⋃ x ∈ hfin.toFinset, ({x} : Set (EuclideanSpace ℝ (Fin k))) := by
        ext x; simp
      have hlt : μH[(0 : ℝ)] (interSet n D D α) < ⊤ := by
        rw [hsub]
        calc μH[(0 : ℝ)] (⋃ x ∈ hfin.toFinset, ({x} : Set (EuclideanSpace ℝ (Fin k))))
            ≤ ∑ x ∈ hfin.toFinset, μH[(0 : ℝ)] ({x} : Set (EuclideanSpace ℝ (Fin k))) :=
              measure_biUnion_finset_le _ _
          _ = (hfin.toFinset.card : ℝ≥0∞) := by simp
          _ < ⊤ := lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _)
      rw [htop] at hlt
      exact (lt_self_iff_false ⊤).mp hlt
  · intro hcond α hα
    refine (interSet_finite_and_ncard_le_of_max_eq_one hn hD hD α fun β hαβ hβ_ne ↦ ?_).1
    have hβ_ne0 : β ≠ 0 := by
      intro h0
      apply hα
      have hle := structReachEq_le hαβ
      rw [h0] at hle
      ext i
      by_contra hi
      exact absurd (FaceCode.le_iff.mp hle i hi) hi
    exact hcond β hβ_ne0 hβ_ne

/-- Piecewise FIP corollary of `hasNeighborFIP_iff`. -/
theorem hasPiecewiseFIP_of_max_eq_one {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D)
    (hcond : ∀ α : FaceCode k, α ≠ 0 → (interSet n D D α).Nonempty →
      ((¬ ∃ β : FaceCode k, structReach n D D α β) → (interDigit n D D α).card = 1) ∧
      ((∃ β : FaceCode k, structReach n D D α β) → interDigit n D D α = ∅)) :
    HasPiecewiseFIP n D :=
  ((hasNeighborFIP_iff hn hD).mpr hcond).hasPiecewiseFIP hn hD

/-- Counterexample to the literal `α = 0` omission in Corollary 12.2 (`230823.tex:682`):
for $k = 1$, $n = 4$, $D = \{1, 2\}$, $K_D$ satisfies both `HasNeighborFIP` and `HasPiecewiseFIP`,
yet $0$ is a maximal vertex of $\Gamma_\Sigma$ with $\#G_0 = 2 \ne 1$. -/
theorem cor13_2_fip_counterexample :
    ∃ (k n : ℕ) (_ : 2 ≤ n) (D : Finset (Fin k → ℤ)) (_ : IsDigitSet n D),
      HasNeighborFIP n D ∧ HasPiecewiseFIP n D ∧
      (interSet n D D 0).Nonempty ∧ (¬ ∃ β : FaceCode k, structReach n D D 0 β) ∧
      (interDigit n D D 0).card ≠ 1 := by
  let D : Finset (Fin 1 → ℤ) := {pt1 1, pt1 2}
  have hD : IsDigitSet 4 D := by
    rw [isDigitSet_iff]
    intro d hd i
    fin_cases i
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> dsimp only [pt1] <;> omega
  have hF_nz : ∀ α : FaceCode 1, α ≠ 0 → interSet 4 D D α = ∅ := by
    intro α hα
    have ha0 : α.val 0 ≠ 0 := by
      intro h0
      apply hα
      ext i; fin_cases i; exact h0
    have hmax : ¬ ∃ β : FaceCode 1, structReach 4 D D α β := by
      rintro ⟨β, hβ⟩
      have hst := structReach_strict_le hβ
      apply hst.2
      ext i; fin_cases i
      have h0 : α.val 0 = β.val 0 := FaceCode.le_iff.mp hst.1 0 ha0
      simpa using h0
    have hGe : interDigit 4 D D α = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      rw [mem_interDigit_iff] at hd
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd.1 with rfl | rfl <;> rcases hd.2 with h2 | h2 <;>
        have hc := congr_fun h2 0 <;> rcases α.prop 0 with ha | ha | ha <;>
        simp [pt1, ha] at hc <;> exact absurd ha ha0
    rw [interSet_eq_fractalCube_of_maximal (by omega) hD hD hmax, hGe, fractalCube_empty]
  have hnfip : HasNeighborFIP 4 D := by
    rw [hasNeighborFIP_def]
    intro α hα
    rw [hF_nz α hα]
    exact Set.finite_empty
  have h0_ne : (interSet 4 D D 0).Nonempty := by
    rw [interSet_self_zero, fractalCube_nonempty_iff (by omega)]
    exact ⟨pt1 1, by simp [D]⟩
  have h0_max : ¬ ∃ β : FaceCode 1, structReach 4 D D 0 β := by
    rintro ⟨β, hβ⟩
    have hne := structReach_nonempty_end hβ
    rw [hF_nz β (structReach_strict_le hβ).2.symm] at hne
    exact absurd hne (not_nonempty_iff_eq_empty.mpr rfl)
  have hcard0 : (interDigit 4 D D 0).card ≠ 1 := by
    rw [interDigit_zero, Finset.inter_self, Finset.card_pair]
    · decide
    · intro h; have := congr_fun h 0; norm_num [pt1] at this
  exact ⟨1, 4, by omega, D, hD, hnfip, hnfip.hasPiecewiseFIP (by omega) hD,
    h0_ne, h0_max, hcard0⟩

private def pt2 (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then a else b

/-- Counterexample showing `HasPiecewiseOIP` and `HasPiecewiseFIP` do not imply `HasNeighborFIP`
or `HasNeighborOIP`: for $k = 2$, $n = 3$, $D = \{0, 2\}^2$ (so $K_D = C \times C$), distinct
pieces $S_{d_1}(K)$ and $S_{d_2}(K)$ are disjoint, whereas $\#G_{(1,0)} = 2$ makes $F_{(1,0)}$
uncountable. -/
theorem cor13_2_piecewise_ne_neighbor_counterexample :
    ∃ (k n : ℕ) (_ : 2 ≤ n) (D : Finset (Fin k → ℤ)) (_ : IsDigitSet n D),
      HasPiecewiseOIP n D ∧ HasPiecewiseFIP n D ∧
      ¬ HasNeighborFIP n D ∧ ¬ HasNeighborOIP n D := by
  let D : Finset (Fin 2 → ℤ) := {pt2 0 0, pt2 0 2, pt2 2 0, pt2 2 2}
  have hD : IsDigitSet 3 D := by
    rw [isDigitSet_iff]
    intro d hd i
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> fin_cases i <;> dsimp only [pt2] <;> omega
  have hpoip : HasPiecewiseOIP 3 D := by
    rw [hasPiecewiseOIP_def]
    intro d₁ hd₁ d₂ hd₂ hne
    have hex : ∃ i : Fin 2, d₁ i ≠ d₂ i := by
      by_contra hnone; apply hne; ext i; push Not at hnone; exact hnone i
    obtain ⟨i, hi⟩ := hex
    have hbd : ∀ d ∈ D, d i = 0 ∨ d i = 2 := by
      intro d hd
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [pt2]
    have hgt : 1 < |d₂ i - d₁ i| := by
      rw [lt_abs]
      rcases hbd d₁ hd₁ with h1 | h1 <;> rcases hbd d₂ hd₂ with h2 | h2 <;>
        first | exact absurd (h1.trans h2.symm) hi | omega
    rw [digitSim_inter_empty_of_coord_gt_one (by omega) hD hgt]
    exact Set.subsingleton_empty
  have hpfip : HasPiecewiseFIP 3 D := fun d₁ hd₁ d₂ hd₂ hne ↦ (hpoip d₁ hd₁ d₂ hd₂ hne).finite
  let α : FaceCode 2 := ⟨fun i ↦ if i = 0 then 1 else 0,
    fun i ↦ by fin_cases i <;> simp⟩
  have hα_ne : α ≠ 0 := by
    intro h0
    have := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h0
    norm_num [α] at this
  have hmem1 : pt2 2 0 ∈ interDigit 3 D D α := by
    rw [mem_interDigit_iff]
    refine ⟨by simp [D], ?_⟩
    have heq : pt2 2 0 - (((3 : ℕ) : ℤ) - 1) • α.val = pt2 0 0 := by
      ext i; fin_cases i <;> simp [pt2, α]
    rw [heq]; simp [D]
  have hmem2 : pt2 2 2 ∈ interDigit 3 D D α := by
    rw [mem_interDigit_iff]
    refine ⟨by simp [D], ?_⟩
    have heq : pt2 2 2 - (((3 : ℕ) : ℤ) - 1) • α.val = pt2 0 2 := by
      ext i; fin_cases i <;> simp [pt2, α]
    rw [heq]; simp [D]
  have hne_pts : pt2 2 0 ≠ pt2 2 2 := by
    intro h; have := congr_fun h 1; norm_num [pt2] at this
  have hcard : 1 < (interDigit 3 D D α).card := by
    have hsub : ({pt2 2 0, pt2 2 2} : Finset (Fin 2 → ℤ)) ⊆ interDigit 3 D D α := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne_pts] at hc
    omega
  have hunc : ¬ (interSet 3 D D α).Countable :=
    interSet_uncountable_of_two_le (by omega) hD hD (structReachEq_refl _ _ _) hcard
  have hnfip : ¬ HasNeighborFIP 3 D := fun h ↦ hunc (h α hα_ne).countable
  have hnoip : ¬ HasNeighborOIP 3 D := fun h ↦ hnfip h.hasNeighborFIP
  exact ⟨2, 3, by omega, D, hD, hpoip, hpfip, hnfip, hnoip⟩

end

end Papers.arxiv_2410_03388

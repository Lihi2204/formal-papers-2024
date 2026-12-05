module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Murali, Sithembele Nkonkobe,
   "Extended Equivalence of Fuzzy Sets", arXiv:2406.16951 (v1),
   https://arxiv.org/abs/2406.16951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import «Papers».arxiv_2406_16951.Defs

/-!
# Recurrence Identities for Tight Equivalence Counts

Formalization of the combinatorial recurrence identities of Section 3 of Venkat Murali and
Sithembele Nkonkobe, *Extended Equivalence of Fuzzy Sets* (`arXiv:2406.16951v1`):

1. **Theorem 3.1** (`theoreom:3` / `equation:5`, lines 160–173):
   - `f₂Formula_add_eq_four_mul_f₀Formula`: natural-number form
     $F_{n,2}(k) + 3 F_{n,0}(k-1) + \sum_{i=1}^n \binom{n}{i} F_{n-i,0}(k-1) = 4 F_{n,0}(k)$
     for $k \ge 1$.
   - `f₂Formula_eq_four_mul_f₀Formula_sub`: integer subtraction form
     $F_{n,2}(k) = 4 F_{n,0}(k) - 3 F_{n,0}(k-1) - \sum_{i=1}^n \binom{n}{i} F_{n-i,0}(k-1)$
     for $k \ge 1$.
2. **Theorem 3.2** (`equation:7`, lines 176–189):
   - `f₂Formula_succ`:
     $F_{n+1,2}(k) = 2 F_{n,2}(k) + (k + 1) \sum_{i=0}^n \binom{n}{i} F_{n-i,2}(k + 1)$.
-/

public section

namespace Papers.arxiv_2406_16951

section RecurrencesAndIdentities

private lemma sum_range_sub (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), f (n - i) = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ' (fun i ↦ f (n + 1 - i)), Finset.sum_range_succ f, Nat.sub_zero]
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [ih]

private lemma sum_range_choose_two_pow (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), n.choose i = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ' (fun i ↦ (n + 1).choose i)]
    simp only [Nat.choose_zero_right]
    have hpas : ∀ i ∈ Finset.range (n + 1),
        (n + 1).choose (i + 1) = n.choose (i + 1) + n.choose i := fun i _ ↦ by
      rw [Nat.choose_succ_succ n i]; ring
    rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
    have h1 := Finset.sum_range_succ (fun i ↦ n.choose (i + 1)) n
    have h2 := Finset.sum_range_succ' (fun i ↦ n.choose i) n
    simp only [Nat.choose_succ_self, add_zero, Nat.choose_zero_right] at h1 h2
    rw [h1, ih, pow_succ]
    linarith

private lemma succ_mul_choose_eq_mul_succ (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      have hc1 : (n + 1 + 1).choose (k + 1 + 1) =
          (n + 1).choose (k + 1) + (n + 1).choose (k + 2) := Nat.choose_succ_succ (n + 1) (k + 1)
      have hc2 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
      calc
        (n + 1 + 1) * (n + 1).choose (k + 1)
          = (n + 1 + 1) * (n.choose k + n.choose (k + 1)) := by rw [hc2]
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) +
              (n.choose k + n.choose (k + 1)) := by ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
              (n + 1).choose (k + 1) := by rw [h2, h1, ← hc2]
        _ = (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1) := by rw [hc1]; ring

private lemma stirlingSecond_succ_succ_eq_sum (n l : ℕ) :
    (n + 1).stirlingSecond (l + 1) =
      ∑ j ∈ Finset.range (n + 1), n.choose j * j.stirlingSecond l := by
  induction n generalizing l with
  | zero => cases l <;> simp [Nat.stirlingSecond_succ_succ]
  | succ n ih =>
    cases l with
    | zero =>
      rw [Nat.stirlingSecond_one_right,
        Finset.sum_range_succ' (fun j ↦ (n + 1).choose j * j.stirlingSecond 0)]
      simp
    | succ m =>
      rw [Finset.sum_range_succ' (fun j ↦ (n + 1).choose j * j.stirlingSecond (m + 1))]
      simp only [Nat.stirlingSecond_zero_succ, mul_zero, add_zero]
      have hpas : ∀ i ∈ Finset.range (n + 1),
          (n + 1).choose (i + 1) * (i + 1).stirlingSecond (m + 1) =
            n.choose (i + 1) * (i + 1).stirlingSecond (m + 1) +
              n.choose i * ((m + 1) * i.stirlingSecond (m + 1) + i.stirlingSecond m) := by
        intro i _
        rw [Nat.choose_succ_succ, Nat.stirlingSecond_succ_succ]
        ring
      rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
      have hshift :
          ∑ i ∈ Finset.range (n + 1), n.choose (i + 1) * (i + 1).stirlingSecond (m + 1) =
            ∑ j ∈ Finset.range (n + 1), n.choose j * j.stirlingSecond (m + 1) := by
        have h1 := Finset.sum_range_succ' (fun j ↦ n.choose j * j.stirlingSecond (m + 1)) n
        have h2 := Finset.sum_range_succ
          (fun i ↦ n.choose (i + 1) * (i + 1).stirlingSecond (m + 1)) n
        simp only [Nat.stirlingSecond_zero_succ, mul_zero, add_zero, Nat.choose_succ_self,
          zero_mul] at h1 h2
        rw [h2, h1]
      rw [hshift, ← ih (m + 1)]
      have hsplit2 :
          ∑ i ∈ Finset.range (n + 1),
              n.choose i * ((m + 1) * i.stirlingSecond (m + 1) + i.stirlingSecond m) =
            (m + 1) * ∑ i ∈ Finset.range (n + 1), n.choose i * i.stirlingSecond (m + 1) +
              ∑ i ∈ Finset.range (n + 1), n.choose i * i.stirlingSecond m := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (n.choose _) (m + 1),
          ← Finset.mul_sum]
      rw [hsplit2, ← ih (m + 1), ← ih m, Nat.stirlingSecond_succ_succ]
      ring

private lemma succ_mul_stirlingSecond_eq_sum (n l : ℕ) :
    (l + 1) * n.stirlingSecond (l + 1) =
      ∑ i ∈ Finset.Icc 1 n, n.choose i * (n - i).stirlingSecond l := by
  have h1 := stirlingSecond_succ_succ_eq_sum n l
  rw [Nat.stirlingSecond_succ_succ, ← sum_range_sub (fun i ↦ n.choose i * i.stirlingSecond l),
    Finset.sum_range_succ' (fun i ↦ n.choose (n - i) * (n - i).stirlingSecond l)] at h1
  simp only [Nat.sub_zero, Nat.choose_self, one_mul] at h1
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, ?_⟩
    rintro ⟨a, ha, hax⟩
    exact ⟨by omega, by omega⟩
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  have hsymm :
      ∑ a ∈ Finset.range n, n.choose (n - (a + 1)) * (n - (a + 1)).stirlingSecond l =
        ∑ a ∈ Finset.range n, n.choose (a + 1) * (n - (a + 1)).stirlingSecond l := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have han : a + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp ha)
    rw [Nat.choose_symm han]
  rw [hsymm] at h1
  exact Nat.add_right_cancel h1

private lemma f₀Formula_succ_first (m n : ℕ) :
    f₀Formula (m + 1) n =
      f₀Formula m n + ∑ i ∈ Finset.Icc 1 n, n.choose i * f₀Formula (m + 1) (n - i) := by
  rw [f₀Formula_def, f₀Formula_def,
    Finset.sum_range_succ' (fun r ↦ (m + 1 + r).choose r * r.factorial * n.stirlingSecond r),
    Finset.sum_range_succ' (fun r ↦ (m + r).choose r * r.factorial * n.stirlingSecond r)]
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.factorial_zero, mul_one]
  have hpas : ∀ l ∈ Finset.range n,
      (m + 1 + (l + 1)).choose (l + 1) * (l + 1).factorial * n.stirlingSecond (l + 1) =
        (m + (l + 1)).choose (l + 1) * (l + 1).factorial * n.stirlingSecond (l + 1) +
          (m + 1 + l).choose l * l.factorial * ((l + 1) * n.stirlingSecond (l + 1)) := by
    intro l _
    have hch : (m + 1 + (l + 1)).choose (l + 1) =
        (m + (l + 1)).choose (l + 1) + (m + 1 + l).choose l := by
      have heq1 : m + 1 + (l + 1) = (m + 1 + l) + 1 := by omega
      have heq2 : m + (l + 1) = m + 1 + l := by omega
      rw [heq1, heq2, Nat.choose_succ_succ]
      ring
    rw [hch, Nat.factorial_succ]
    ring
  rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
  have htail :
      ∑ l ∈ Finset.range n,
          (m + 1 + l).choose l * l.factorial * ((l + 1) * n.stirlingSecond (l + 1)) =
        ∑ i ∈ Finset.Icc 1 n, n.choose i * f₀Formula (m + 1) (n - i) := by
    simp_rw [succ_mul_stirlingSecond_eq_sum n, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    rw [f₀Formula_def]
    have htrunc :
        ∑ l ∈ Finset.range n,
            (m + 1 + l).choose l * l.factorial * (n.choose i * (n - i).stirlingSecond l) =
          ∑ l ∈ Finset.range (n - i + 1),
            (m + 1 + l).choose l * l.factorial * (n.choose i * (n - i).stirlingSecond l) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega : n - i + 1 ≤ n))
        fun l _ hnot ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hnot
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n - i < l), mul_zero, mul_zero]
    rw [htrunc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [htail]
  ring

/-- **Theorem 3.1** (`theoreom:3` / `equation:5`, lines 160–173), natural-number form:
for `1 ≤ k` and all `n : ℕ`,
`F_{n,2}(k) + 3 F_{n,0}(k - 1) + ∑_{i=1}^n \binom{n}{i} F_{n - i, 0}(k - 1) = 4 F_{n,0}(k)`. -/
theorem f₂Formula_add_eq_four_mul_f₀Formula {k n : ℕ} (hk : 1 ≤ k) :
    f₂Formula k n + 3 * f₀Formula (k - 1) n +
      ∑ i ∈ Finset.Icc 1 n, n.choose i * f₀Formula (k - 1) (n - i) = 4 * f₀Formula k n := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hIcc : ∀ r : ℕ, Finset.Icc 1 r = (Finset.range r).image (· + 1) := by
    intro r; ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, ?_⟩
    rintro ⟨a, ha, hax⟩
    exact ⟨by omega, by omega⟩
  have hpow_split : ∀ j : ℕ,
      2 ^ (j + 1) = 2 + ∑ a ∈ Finset.Icc 1 j, (j + 1).choose a := by
    intro j
    have hbin := sum_range_choose_two_pow (j + 1)
    rw [← hbin, Finset.sum_range_succ (fun i ↦ (j + 1).choose i),
      Finset.sum_range_succ' (fun i ↦ (j + 1).choose i)]
    simp only [Nat.choose_self, Nat.choose_zero_right, hIcc j,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), Nat.succ_eq_add_one]
    omega
  rw [f₂Formula_def, ← sum_range_sub (fun i ↦
    n.choose i *
      (∑ l ∈ Finset.range (i + 1), l.factorial * i.stirlingSecond l * (m + 1 + l).choose l) *
      2 ^ (n - i))]
  have hf₂_rewrite :
      ∑ j ∈ Finset.range (n + 1),
          n.choose (n - j) *
            (∑ l ∈ Finset.range (n - j + 1),
              l.factorial * (n - j).stirlingSecond l * (m + 1 + l).choose l) *
            2 ^ (n - (n - j)) =
        f₀Formula (m + 1) n +
          ∑ j ∈ Finset.Icc 1 n, n.choose j * f₀Formula (m + 1) (n - j) * 2 ^ j := by
    rw [Finset.sum_range_succ' (fun j ↦
      n.choose (n - j) *
        (∑ l ∈ Finset.range (n - j + 1),
          l.factorial * (n - j).stirlingSecond l * (m + 1 + l).choose l) *
        2 ^ (n - (n - j)))]
    simp only [Nat.sub_zero, Nat.choose_self, Nat.sub_self, pow_zero, one_mul, mul_one, hIcc n,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    rw [add_comm]
    congr 1
    · rw [f₀Formula_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have han : a + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp ha)
      rw [Nat.choose_symm han, Nat.sub_sub_self han, f₀Formula_def]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
  rw [hf₂_rewrite]
  have hsum_pow :
      ∑ j ∈ Finset.Icc 1 n, n.choose j * f₀Formula (m + 1) (n - j) * 2 ^ j =
        2 * ∑ j ∈ Finset.Icc 1 n, n.choose j * f₀Formula (m + 1) (n - j) +
          ∑ j ∈ Finset.Icc 1 n,
            n.choose j *
              (∑ a ∈ Finset.Icc 1 (n - j), (n - j).choose a * f₀Formula (m + 1) (n - j - a)) := by
    rw [hIcc n, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    have hterm_j : ∀ t ∈ Finset.range n,
        n.choose (t + 1) * f₀Formula (m + 1) (n - (t + 1)) * 2 ^ (t + 1) =
          2 * (n.choose (t + 1) * f₀Formula (m + 1) (n - (t + 1))) +
            ∑ a ∈ Finset.Icc 1 t,
              n.choose a *
                ((n - a).choose (t + 1 - a) * f₀Formula (m + 1) (n - a - (t + 1 - a))) := by
      intro t ht
      have htn : t + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      rw [hpow_split t, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hat : a ≤ t := (Finset.mem_Icc.mp ha).2
        have hsub_eq : n - (t + 1) = n - a - (t + 1 - a) := by omega
        have hch_eq : n.choose (t + 1) * (t + 1).choose a =
            n.choose a * (n - a).choose (t + 1 - a) := Nat.choose_mul (by omega)
        rw [hsub_eq, ← mul_assoc, mul_right_comm (n.choose (t + 1)) _ ((t + 1).choose a), hch_eq]
    rw [Finset.sum_congr rfl hterm_j, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : Σ t : ℕ, ℕ ↦ (⟨p.2 - 1, p.1 + 1 - p.2⟩ : Σ j : ℕ, ℕ))
      (fun q : Σ j : ℕ, ℕ ↦ (⟨q.1 + q.2, q.1 + 1⟩ : Σ t : ℕ, ℕ))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨t, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨ht, ha1, hat⟩
      omega
    · rintro ⟨j, b⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq ⊢
      rcases hq with ⟨hj, hb1, hbj⟩
      omega
    · rintro ⟨t, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      rcases hp with ⟨ht, ha1, hat⟩
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
    · rintro ⟨j, b⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
      rcases hq with ⟨hj, hb1, hbj⟩
      exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
    · rintro ⟨t, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      rcases hp with ⟨ht, ha1, hat⟩
      have ha_succ : (a - 1).succ = a := by omega
      dsimp only
      rw [ha_succ]
  have hinner :
      ∑ j ∈ Finset.Icc 1 n,
          n.choose j *
            (∑ a ∈ Finset.Icc 1 (n - j), (n - j).choose a * f₀Formula (m + 1) (n - j - a)) +
        ∑ j ∈ Finset.Icc 1 n, n.choose j * f₀Formula m (n - j) =
      ∑ j ∈ Finset.Icc 1 n, n.choose j * f₀Formula (m + 1) (n - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, add_comm, ← f₀Formula_succ_first m (n - j)]
  have hmain := f₀Formula_succ_first m n
  omega

/-- **Theorem 3.1** (`theoreom:3` / `equation:5`, lines 160–173), integer form:
for `1 ≤ k` and all `n : ℕ`,
`(f₂Formula k n : ℤ) =
  4 * f₀Formula k n - 3 * f₀Formula (k - 1) n -
    ∑_{i=1}^n \binom{n}{i} f₀Formula (k - 1) (n - i)`. -/
theorem f₂Formula_eq_four_mul_f₀Formula_sub {k n : ℕ} (hk : 1 ≤ k) :
    (f₂Formula k n : ℤ) =
      4 * f₀Formula k n - 3 * f₀Formula (k - 1) n -
        ∑ i ∈ Finset.Icc 1 n, (n.choose i : ℤ) * f₀Formula (k - 1) (n - i) := by
  have hnat := congr_arg (Nat.cast : ℕ → ℤ) (f₂Formula_add_eq_four_mul_f₀Formula (n := n) hk)
  push_cast at hnat
  linarith

private lemma f₀Formula_succ_second (k m : ℕ) :
    f₀Formula k (m + 1) =
      (k + 1) * ∑ s ∈ Finset.range (m + 1), m.choose s * f₀Formula (k + 1) s := by
  have hrel : f₀Formula k (m + 1) + (k + 1) * f₀Formula k m =
      2 * (k + 1) * f₀Formula (k + 1) m := by
    rw [f₀Formula_def,
      Finset.sum_range_succ' (fun r ↦ (k + r).choose r * r.factorial * (m + 1).stirlingSecond r)]
    simp only [Nat.stirlingSecond_succ_zero, mul_zero, add_zero]
    have hstep : ∀ l ∈ Finset.range (m + 1),
        (k + (l + 1)).choose (l + 1) * (l + 1).factorial * (m + 1).stirlingSecond (l + 1) =
          (k + 1) * ((k + 1 + l).choose l * l.factorial * m.stirlingSecond l) +
            ((l + 1) * ((k + (l + 1)).choose (l + 1) * (l + 1).factorial)) *
              m.stirlingSecond (l + 1) := by
      intro l _
      rw [Nat.stirlingSecond_succ_succ]
      have hch : (k + (l + 1)).choose (l + 1) * (l + 1).factorial =
          (k + 1) * ((k + 1 + l).choose l * l.factorial) := by
        have h1 : (k + (l + 1)).choose (l + 1) * (l + 1) = (k + l + 1) * (k + l).choose l := by
          have := succ_mul_choose_eq_mul_succ (k + l) l
          have heq : k + (l + 1) = k + l + 1 := by omega
          rw [heq]; exact this.symm
        have h2 : (k + 1 + l).choose l * (k + 1) = (k + l + 1) * (k + l).choose l := by
          have := Nat.choose_mul_succ_eq (k + l) l
          have heq1 : k + l + 1 - l = k + 1 := by omega
          have heq2 : k + 1 + l = k + l + 1 := by omega
          rw [heq1] at this; rw [heq2]; linarith
        rw [Nat.factorial_succ, ← mul_assoc, h1, ← h2]
        ring
      rw [mul_add, ← mul_assoc, hch]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← f₀Formula_def]
    have hr_id :
        ∑ r ∈ Finset.range (m + 1),
            (r * ((k + r).choose r * r.factorial)) * m.stirlingSecond r +
          (k + 1) * f₀Formula k m =
        (k + 1) * f₀Formula (k + 1) m := by
      rw [f₀Formula_def, f₀Formula_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hch2 : (k + 1 + r).choose r * (k + 1) = (k + r + 1) * (k + r).choose r := by
        have := Nat.choose_mul_succ_eq (k + r) r
        have heq1 : k + r + 1 - r = k + 1 := by omega
        have heq2 : k + 1 + r = k + r + 1 := by omega
        rw [heq1] at this; rw [heq2]; linarith
      calc
        r * ((k + r).choose r * r.factorial) * m.stirlingSecond r +
            (k + 1) * ((k + r).choose r * r.factorial * m.stirlingSecond r)
          = ((k + r + 1) * (k + r).choose r) * r.factorial * m.stirlingSecond r := by ring
        _ = ((k + 1 + r).choose r * (k + 1)) * r.factorial * m.stirlingSecond r := by rw [hch2]
        _ = (k + 1) * ((k + 1 + r).choose r * r.factorial * m.stirlingSecond r) := by ring
    have hzero_term :
        ∑ l ∈ Finset.range (m + 1),
            (l + 1) * ((k + (l + 1)).choose (l + 1) * (l + 1).factorial) *
              m.stirlingSecond (l + 1) =
          ∑ r ∈ Finset.range (m + 1),
            (r * ((k + r).choose r * r.factorial)) * m.stirlingSecond r := by
      have h1 := Finset.sum_range_succ'
        (fun r ↦ (r * ((k + r).choose r * r.factorial)) * m.stirlingSecond r) m
      have h2 := Finset.sum_range_succ
        (fun l ↦ (l + 1) * ((k + (l + 1)).choose (l + 1) * (l + 1).factorial) *
          m.stirlingSecond (l + 1)) m
      simp only [zero_mul, add_zero,
        Nat.stirlingSecond_eq_zero_of_lt (by omega : m < m + 1), mul_zero] at h1 h2
      rw [h2, h1]
    rw [hzero_term]
    linarith
  have hsum_refl :
      ∑ s ∈ Finset.range (m + 1), m.choose s * f₀Formula (k + 1) s =
        f₀Formula (k + 1) m + ∑ i ∈ Finset.Icc 1 m, m.choose i * f₀Formula (k + 1) (m - i) := by
    rw [← sum_range_sub (fun s ↦ m.choose s * f₀Formula (k + 1) s),
      Finset.sum_range_succ' (fun s ↦ m.choose (m - s) * f₀Formula (k + 1) (m - s))]
    simp only [Nat.sub_zero, Nat.choose_self, one_mul]
    rw [add_comm]
    congr 1
    have hIcc : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, ?_⟩
      rintro ⟨a, ha, hax⟩
      exact ⟨by omega, by omega⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp ha)
    rw [Nat.choose_symm ham]
  have hfirst := f₀Formula_succ_first k m
  rw [hsum_refl]
  have hmul : (k + 1) * (f₀Formula (k + 1) m +
      ∑ i ∈ Finset.Icc 1 m, m.choose i * f₀Formula (k + 1) (m - i)) +
      (k + 1) * f₀Formula k m = 2 * (k + 1) * f₀Formula (k + 1) m := by
    calc
      (k + 1) * (f₀Formula (k + 1) m +
          ∑ i ∈ Finset.Icc 1 m, m.choose i * f₀Formula (k + 1) (m - i)) +
          (k + 1) * f₀Formula k m
        = (k + 1) * (f₀Formula (k + 1) m +
            (f₀Formula k m + ∑ i ∈ Finset.Icc 1 m, m.choose i * f₀Formula (k + 1) (m - i))) := by
          ring
      _ = (k + 1) * (f₀Formula (k + 1) m + f₀Formula (k + 1) m) := by rw [← hfirst]
      _ = 2 * (k + 1) * f₀Formula (k + 1) m := by ring
  linarith

/-- **Theorem 3.2** (`equation:7`, lines 176–189): recurrence relation for `f₂Formula`:
`f₂Formula k (n + 1) =
  2 * f₂Formula k n + (k + 1) * ∑_{i=0}^n \binom{n}{i} f₂Formula (k + 1) (n - i)`. -/
theorem f₂Formula_succ (k n : ℕ) :
    f₂Formula k (n + 1) =
      2 * f₂Formula k n +
        (k + 1) * ∑ i ∈ Finset.range (n + 1), n.choose i * f₂Formula (k + 1) (n - i) := by
  have hrew : ∀ (c m : ℕ),
      f₂Formula c m = ∑ j ∈ Finset.range (m + 1), m.choose j * f₀Formula c j * 2 ^ (m - j) := by
    intro c m; rw [f₂Formula_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [f₀Formula_def]; congr 1; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  have hf₀_zero : ∀ c : ℕ, f₀Formula c 0 = 1 := fun c ↦ by simp [f₀Formula_def]
  rw [hrew k (n + 1),
    Finset.sum_range_succ' (fun j ↦ (n + 1).choose j * f₀Formula k j * 2 ^ (n + 1 - j))]
  simp only [Nat.choose_zero_right, hf₀_zero, mul_one, one_mul, Nat.sub_zero]
  have hpas : ∀ j ∈ Finset.range (n + 1),
      (n + 1).choose (j + 1) * f₀Formula k (j + 1) * 2 ^ (n + 1 - (j + 1)) =
        n.choose (j + 1) * f₀Formula k (j + 1) * 2 ^ (n - (j + 1)) * 2 +
          n.choose j * f₀Formula k (j + 1) * 2 ^ (n - j) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : n + 1 - (j + 1) = n - j := by omega
    rw [hsub1, Nat.choose_succ_succ]
    by_cases hlt : j < n
    · have hpow : 2 ^ (n - j) = 2 ^ (n - (j + 1)) * 2 := by
        have : n - j = (n - (j + 1)) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow]; ring
    · have heq : j = n := by omega
      subst heq; simp
  rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
  have hfirst_part :
      ∑ j ∈ Finset.range (n + 1),
          n.choose (j + 1) * f₀Formula k (j + 1) * 2 ^ (n - (j + 1)) * 2 + 2 ^ (n + 1) =
        2 * f₂Formula k n := by
    rw [hrew k n, Finset.mul_sum,
      Finset.sum_range_succ' (fun j ↦ 2 * (n.choose j * f₀Formula k j * 2 ^ (n - j)))]
    simp only [Nat.choose_zero_right, hf₀_zero, mul_one, one_mul, Nat.sub_zero]
    have hpow2 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
    rw [hpow2]
    congr 1
    have h1 := Finset.sum_range_succ
      (fun j ↦ n.choose (j + 1) * f₀Formula k (j + 1) * 2 ^ (n - (j + 1)) * 2) n
    simp only [Nat.choose_succ_self, zero_mul, add_zero] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hsecond_part :
      ∑ j ∈ Finset.range (n + 1), n.choose j * f₀Formula k (j + 1) * 2 ^ (n - j) =
        (k + 1) * ∑ i ∈ Finset.range (n + 1), n.choose i * f₂Formula (k + 1) (n - i) := by
    have hstep2 : ∀ j : ℕ,
        f₀Formula k (j + 1) =
          (k + 1) * ∑ s ∈ Finset.range (j + 1), j.choose s * f₀Formula (k + 1) s :=
      fun j ↦ f₀Formula_succ_second k j
    simp_rw [hstep2]
    have hpull :
        ∑ j ∈ Finset.range (n + 1),
            n.choose j *
              ((k + 1) * ∑ s ∈ Finset.range (j + 1), j.choose s * f₀Formula (k + 1) s) *
              2 ^ (n - j) =
          (k + 1) * ∑ j ∈ Finset.range (n + 1),
            n.choose j *
              (∑ s ∈ Finset.range (j + 1), j.choose s * f₀Formula (k + 1) s) *
              2 ^ (n - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hpull]
    congr 1
    have hlhs_sigma :
        ∑ j ∈ Finset.range (n + 1),
            n.choose j *
              (∑ s ∈ Finset.range (j + 1), j.choose s * f₀Formula (k + 1) s) *
              2 ^ (n - j) =
          ∑ p ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.range (j + 1)),
            n.choose p.1 * (p.1.choose p.2 * f₀Formula (k + 1) p.2) * 2 ^ (n - p.1) := by
      have hexp :
          ∑ j ∈ Finset.range (n + 1),
              n.choose j *
                (∑ s ∈ Finset.range (j + 1), j.choose s * f₀Formula (k + 1) s) *
                2 ^ (n - j) =
            ∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (j + 1),
              n.choose j * (j.choose s * f₀Formula (k + 1) s) * 2 ^ (n - j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hexp, Finset.sum_sigma']
    have hrhs_sigma :
        ∑ i ∈ Finset.range (n + 1), n.choose i * f₂Formula (k + 1) (n - i) =
          ∑ q ∈ (Finset.range (n + 1)).sigma (fun i ↦ Finset.range (n - i + 1)),
            n.choose q.1 *
              ((n - q.1).choose q.2 * f₀Formula (k + 1) q.2 * 2 ^ (n - q.1 - q.2)) := by
      have hexp :
          ∑ i ∈ Finset.range (n + 1), n.choose i * f₂Formula (k + 1) (n - i) =
            ∑ i ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - i + 1),
              n.choose i * ((n - i).choose s * f₀Formula (k + 1) s * 2 ^ (n - i - s)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrew (k + 1) (n - i), Finset.mul_sum]
      rw [hexp, Finset.sum_sigma']
    rw [hlhs_sigma, hrhs_sigma]
    refine Finset.sum_nbij'
      (fun p : Σ j : ℕ, ℕ ↦ (⟨p.1 - p.2, p.2⟩ : Σ i : ℕ, ℕ))
      (fun q : Σ i : ℕ, ℕ ↦ (⟨q.1 + q.2, q.2⟩ : Σ j : ℕ, ℕ))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp ⊢
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hq ⊢
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp
      exact Sigma.ext (by dsimp; omega) HEq.rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hq
      exact Sigma.ext (by dsimp; omega) HEq.rfl
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hsj : p.2 ≤ p.1 := Nat.lt_succ_iff.mp hp.2
      have hsub1 : n - p.1 = n - (p.1 - p.2) - p.2 := by omega
      have hsub2 : p.1 - (p.1 - p.2) = p.2 := by omega
      have hch : n.choose p.1 * p.1.choose p.2 =
          n.choose (p.1 - p.2) * (n - (p.1 - p.2)).choose p.2 := by
        rw [← Nat.choose_symm hsj, Nat.choose_mul (by omega : p.1 - p.2 ≤ p.1), hsub2]
      calc
        n.choose p.1 * (p.1.choose p.2 * f₀Formula (k + 1) p.2) * 2 ^ (n - p.1)
          = (n.choose p.1 * p.1.choose p.2) * f₀Formula (k + 1) p.2 * 2 ^ (n - p.1) := by ring
        _ = (n.choose (p.1 - p.2) * (n - (p.1 - p.2)).choose p.2) * f₀Formula (k + 1) p.2 *
              2 ^ (n - (p.1 - p.2) - p.2) := by rw [hch, hsub1]
        _ = n.choose (p.1 - p.2) *
              ((n - (p.1 - p.2)).choose p.2 * f₀Formula (k + 1) p.2 *
                2 ^ (n - (p.1 - p.2) - p.2)) := by ring
  linarith

end RecurrencesAndIdentities

end Papers.arxiv_2406_16951

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Periodicity and Three Squares Lemma (`arXiv:2409.14559`)

Proves the word-periodicity foundations from Section 2 and Section 4.2 of Jakub Radoszewski and
Wiktor Zuba, *"Computing String Covers in Sublinear Time"* (`arXiv:2409.14559`):

* Fine and Wilf's Periodicity Lemma (`\label{perlemma}`, `main.tex:189-191`), in both the sharp
  `p + q - gcd(p, q) ≤ |U|` form and the paper's `p + q ≤ |U|` form.
* Lemma `\label{lem:3occs}` (`main.tex:394-396`): three occurrences of `X` in `Y` with
  `|X| < |Y| < 2|X|` imply `X` is periodic.
* Lemma `\label{lem:3sq}` (`main.tex:195-197`, Three Squares Lemma): disproof of the literal
  strict inequality `|Z| > |X| + |Y|` (`three_squares_strict_disproof`) together with the sharp
  Crochemore–Rytter (1995) inequality `|X| + |Y| ≤ |Z|` (`three_squares_lemma`) and the resulting
  `O(log n)` count and reciprocal-sum bounds on primitively rooted square prefixes.

## Main results

* `Papers.arxiv_2409_14559.fine_and_wilf_strong`, `fine_and_wilf`: Fine and Wilf's Periodicity
  Lemma.
* `Papers.arxiv_2409_14559.three_occurrences_periodic`: Lemma `\label{lem:3occs}`.
* `Papers.arxiv_2409_14559.three_squares_strict_disproof`: counterexample to strict `>`.
* `Papers.arxiv_2409_14559.three_squares_lemma`: sharp Three Squares Lemma `|X| + |Y| ≤ |Z|`.
* `Papers.arxiv_2409_14559.primSquarePrefixHalves_length_le`: at most `2 * log₂ n + 2`
  primitively rooted square prefixes.
* `Papers.arxiv_2409_14559.sum_div_le_of_double_step`: reciprocal-sum bound for geometrically
  doubling sequences.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.Algorithms.Lean.KMP (IsPeriod)

variable {α : Type*}

/-! ## Fine and Wilf's Periodicity Lemma -/

private theorem fine_and_wilf_aux :
    ∀ s : ℕ, ∀ {U : List α} {p q : ℕ}, p + q = s → 0 < p → 0 < q →
      p + q - Nat.gcd p q ≤ U.length → IsPeriod U p → IsPeriod U q →
      IsPeriod U (Nat.gcd p q) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro U p q hs hp hq hlen hpp hpq
    wlog hpq_le : p ≤ q generalizing p q
    · rw [Nat.gcd_comm]
      exact this (by omega) hq hp (by rw [Nat.gcd_comm]; omega) hpq hpp (by omega)
    rcases eq_or_lt_of_le hpq_le with rfl | hlt
    · simpa only [Nat.gcd_self] using hpp
    · set r := q - p with hr_def
      have hr : 0 < r := by omega
      have hgcd_eq : Nat.gcd p q = Nat.gcd p r := by
        have h1 : q = r + p := by omega
        rw [h1, Nat.gcd_add_self_right]
      set g := Nat.gcd p q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hp
      have hg_dvd_p : g ∣ p := Nat.gcd_dvd_left p q
      have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right p q
      have hg_le_r : g ≤ r := Nat.le_of_dvd hr (Nat.dvd_sub hg_dvd_q hg_dvd_p)
      have hdrop_p : IsPeriod (U.drop p) p := isPeriod_drop hpp
      have hdrop_r : IsPeriod (U.drop p) r := by
        intro i hi
        simp only [List.length_drop] at hi
        simp only [List.getElem_drop]
        have hiq : i + q < U.length := by omega
        have hip : i + p < U.length := by omega
        have h1 := hpp i hip
        have h2 := hpq i hiq
        have heq_idx : p + (i + r) = i + q := by omega
        have h3 : U[p + i]'(by omega) = U[i + p]'hip := by congr 1; omega
        have h4 : U[p + (i + r)]'(by omega) = U[i + q]'hiq := by congr 1
        rw [h3, ← h1, h2, ← h4]
      have hdrop_len : p + r - Nat.gcd p r ≤ (U.drop p).length := by
        rw [List.length_drop, ← hgcd_eq]
        omega
      have hdrop_g : IsPeriod (U.drop p) g := by
        rw [hgcd_eq]
        exact ih (p + r) (by omega) rfl hp hr hdrop_len hdrop_p hdrop_r
      intro i hi
      by_cases hip_ge : p ≤ i
      · have h1 := hdrop_g (i - p) (by rw [List.length_drop]; omega)
        simp only [List.getElem_drop] at h1
        have he1 : p + (i - p) = i := by omega
        have he2 : p + (i - p + g) = i + g := by omega
        simpa [he1, he2] using h1
      · have hip_lt : i < p := Nat.lt_of_not_ge hip_ge
        have h2p : 2 * p ≤ U.length := by omega
        have hi_p : i + p < U.length := by omega
        by_cases hig_lt : i + g < p
        · have hig_p : i + g + p < U.length := by omega
          have h1 := hpp i hi_p
          have h2 := hdrop_g i (by rw [List.length_drop]; omega)
          simp only [List.getElem_drop] at h2
          have h3 := hpp (i + g) hig_p
          calc U[i]'(by omega)
              = U[i + p]'hi_p := h1
            _ = U[p + i]'(by omega) := by congr 1; omega
            _ = U[p + (i + g)]'(by omega) := h2
            _ = U[i + g + p]'hig_p := by congr 1; omega
            _ = U[i + g]'hi := h3.symm
        · have hig_ge : p ≤ i + g := Nat.le_of_not_lt hig_lt
          have h1 := hpp i hi_p
          have hmod : i % g = (i + g - p) % g := by
            obtain ⟨k, hk⟩ := hg_dvd_p
            have hk_pos : 1 ≤ k := by
              rcases k with _ | k
              · simp at hk; omega
              · omega
            have hrel : i + g = (i + g - p) + k * g := by rw [Nat.mul_comm, ← hk]; omega
            calc i % g = (i + g) % g := by rw [Nat.add_mod_right]
              _ = ((i + g - p) + k * g) % g := by conv_lhs => rw [hrel]
              _ = (i + g - p) % g := Nat.add_mul_mod_self_right _ _ _
          have h2 := isPeriod_getElem_mod hdrop_g (i := i) (j := i + g - p)
            (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) hmod
          simp only [List.getElem_drop] at h2
          calc U[i]'(by omega)
              = U[i + p]'hi_p := h1
            _ = U[p + i]'(by omega) := by congr 1; omega
            _ = U[p + (i + g - p)]'(by omega) := h2
            _ = U[i + g]'hi := by congr 1; omega

/-- Sharp Fine and Wilf Periodicity Lemma: if `U` has positive periods `p` and `q` with
`p + q - gcd(p, q) ≤ |U|`, then `gcd(p, q)` is a period of `U`. -/
theorem fine_and_wilf_strong {U : List α} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hle : p + q - Nat.gcd p q ≤ U.length) (hper_p : IsPeriod U p) (hper_q : IsPeriod U q) :
    IsPeriod U (Nat.gcd p q) :=
  fine_and_wilf_aux (p + q) rfl hp hq hle hper_p hper_q

/-- Fine and Wilf's Periodicity Lemma (`\label{perlemma}`, `main.tex:189-191`):
if a string `U` has positive periods `p` and `q` and `p + q ≤ |U|`, then `gcd(p, q)` is a
period of `U`. -/
theorem fine_and_wilf {U : List α} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hle : p + q ≤ U.length) (hper_p : IsPeriod U p) (hper_q : IsPeriod U q) :
    IsPeriod U (Nat.gcd p q) :=
  fine_and_wilf_strong hp hq (by omega) hper_p hper_q

/-! ## Three Occurrences Lemma -/

/-- Two occurrences of `X` in `Y` at positions `a ≤ b` induce a period `b - a` of `X`. -/
theorem isPeriod_of_two_occursAt {X Y : List α} {a b : ℕ} (hab : a ≤ b)
    (ha : OccursAt X Y a) (hb : OccursAt X Y b) : IsPeriod X (b - a) := by
  intro t ht
  have h1 := ha.getElem (j := t + (b - a)) ht
  have h2 := hb.getElem (j := t) (by omega)
  have hidx : a + (t + (b - a)) = b + t := by omega
  have h3 : Y[a + (t + (b - a))]'(by have := ha.1; omega) =
      Y[b + t]'(by have := hb.1; omega) := by congr 1
  rw [← h2, ← h3, h1]

/-- Lemma `\label{lem:3occs}` (`main.tex:394-396`): if `|X| < |Y| < 2|X|` and `X` has at least
three occurrences in `Y` as a substring, then `X` is periodic. -/
theorem three_occurrences_periodic {X Y : List α}
    (hXY : X.length < Y.length) (hY2X : Y.length < 2 * X.length)
    {i₁ i₂ i₃ : ℕ} (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (ho1 : OccursAt X Y i₁) (ho2 : OccursAt X Y i₂) (ho3 : OccursAt X Y i₃) :
    IsPeriodic X := by
  have hXpos : 0 < X.length := by omega
  have hp1 : IsPeriod X (i₂ - i₁) := isPeriod_of_two_occursAt h12.le ho1 ho2
  have hp2 : IsPeriod X (i₃ - i₂) := isPeriod_of_two_occursAt h23.le ho2 ho3
  have hi3 : i₃ + X.length ≤ Y.length := ho3.1
  have hsum : (i₂ - i₁) + (i₃ - i₂) < X.length := by omega
  by_cases hle : i₂ - i₁ ≤ i₃ - i₂
  · exact ⟨hXpos, i₂ - i₁, by omega, by omega, hp1⟩
  · exact ⟨hXpos, i₃ - i₂, by omega, by omega, hp2⟩

/-- An aperiodic pattern `P` has at most one occurrence inside any interval of length
`⌊|P| / 2⌋ + 1`. -/
theorem occursAt_eq_of_isAperiodic_of_dist_le {P T : List α} (hA : IsAperiodic P)
    {i j : ℕ} (hi : OccursAt P T i) (hj : OccursAt P T j) (hij : i ≤ j)
    (hdist : 2 * (j - i) ≤ P.length) : i = j := by
  by_contra hne
  have hpos : 0 < j - i := by omega
  have hPpos : 0 < P.length := by omega
  exact hA ⟨hPpos, j - i, hpos, hdist, isPeriod_of_two_occursAt hij hi hj⟩

/-! ## Three Squares Lemma -/

/-- Counterexample refuting the literal strict inequality `|Z| > |X| + |Y|` in
Lemma `\label{lem:3sq}` (`main.tex:195-197`): for `U = 01010010101001`, the three primitively
rooted square prefixes `X² = (01)²`, `Y² = (01010)²`, `Z² = (0101001)²` satisfy
`|X| = 2 < |Y| = 5 < |Z| = 7` and `|Z| = |X| + |Y|`. -/
theorem three_squares_strict_disproof :
    ∃ (U X Y Z : List Bool),
      IsPrimitive X ∧ IsPrimitive Y ∧ IsPrimitive Z ∧
      (X ++ X) <+: U ∧ (Y ++ Y) <+: U ∧ (Z ++ Z) <+: U ∧
      X.length < Y.length ∧ Y.length < Z.length ∧ ¬ (X.length + Y.length < Z.length) := by
  refine ⟨[false, true, false, true, false, false, true,
           false, true, false, true, false, false, true],
          [false, true],
          [false, true, false, true, false],
          [false, true, false, true, false, false, true],
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem prefix_of_prefix_of_length_le {A B U : List α}
    (hA : A <+: U) (hB : B <+: U) (hle : A.length ≤ B.length) : A <+: B := by
  have hAe : A = U.take A.length := List.prefix_iff_eq_take.mp hA
  have hBe : B = U.take B.length := List.prefix_iff_eq_take.mp hB
  rw [List.prefix_iff_eq_take]
  conv_lhs => rw [hAe]
  conv_rhs => rw [hBe]
  rw [List.take_take, Nat.min_eq_left hle]

private theorem square_prefix_period {U A B : List α}
    (hA : (A ++ A) <+: U) (hB : (B ++ B) <+: U)
    (hlt : A.length < B.length) :
    IsPeriod A (B.length - A.length) := by
  intro i hi
  have hAA_pref : (A ++ A) <+: (B ++ B) :=
    prefix_of_prefix_of_length_le hA hB (by simp; omega)
  have hA_pref_U : A <+: U := (List.prefix_append A A).trans hA
  have hB_pref_U : B <+: U := (List.prefix_append B B).trans hB
  have hA_pref_B : A <+: B := prefix_of_prefix_of_length_le hA_pref_U hB_pref_U hlt.le
  have hidx1 : B.length + i < (A ++ A).length := by simp; omega
  have h1 : (A ++ A)[B.length + i]'hidx1 = (B ++ B)[B.length + i]'(by simp; omega) :=
    List.IsPrefix.getElem hAA_pref hidx1
  rw [List.getElem_append_right (by omega : A.length ≤ B.length + i),
      List.getElem_append_right (by omega : B.length ≤ B.length + i)] at h1
  have hBi_eq : B[B.length + i - B.length]'(by omega) = A[i]'(by omega) := by
    have hBi : B[i]'(by omega) = A[i]'(by omega) :=
      (List.IsPrefix.getElem hA_pref_B (by omega)).symm
    simpa [Nat.add_sub_cancel_left] using hBi
  have h3 : A[B.length + i - A.length]'(by omega) = A[i + (B.length - A.length)]'hi := by
    congr 1; omega
  rw [← hBi_eq, ← h1, h3]

private theorem exists_mul_mod_eq_gcd (q d : ℕ) (hq : 0 < q) :
    ∃ m : ℕ, (m * d) % q = Nat.gcd q d % q := by
  have hbez := Nat.gcd_eq_gcd_ab q d
  set b := Nat.gcdB q d
  set r : ℕ := (b % (q : ℤ)).toNat
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hr_nonneg : 0 ≤ b % (q : ℤ) := Int.emod_nonneg b (ne_of_gt hqZ)
  have hr_eq : (r : ℤ) = b % (q : ℤ) := Int.toNat_of_nonneg hr_nonneg
  refine ⟨r, ?_⟩
  have hmodZ : ((r * d : ℕ) : ℤ) % (q : ℤ) = ((Nat.gcd q d : ℕ) : ℤ) % (q : ℤ) := by
    push_cast
    rw [hr_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [hbez, Int.add_comm, Int.mul_comm (q : ℤ), Int.add_mul_emod_self_right, Int.mul_comm]
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hmodZ)

private theorem periodic_of_mod_shift {X : List α} {q d : ℕ} (hq : 0 < q)
    (hper_q : IsPeriod X q) (hshift : ∀ i, i < q →
      ∀ (h1 : i < X.length) (h2 : (i + d) % q < X.length), X[i]'h1 = X[(i + d) % q]'h2)
    (hqX : q ≤ X.length) : IsPeriod X (Nat.gcd q d) := by
  have hiter : ∀ (m i : ℕ) (hi : i < q),
      X[i]'(by omega) = X[(i + m * d) % q]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ hq) hqX) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      simp [Nat.mod_eq_of_lt hi]
    | succ m ih =>
      intro i hi
      have hlt : (i + m * d) % q < q := Nat.mod_lt _ hq
      have h1 := ih i hi
      have h2 := hshift ((i + m * d) % q) hlt (by omega)
        (Nat.lt_of_lt_of_le (Nat.mod_lt _ hq) hqX)
      have hmod : ((i + m * d) % q + d) % q = (i + (m + 1) * d) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]
        congr 1; omega
      rw [h1, h2]
      congr 1
  obtain ⟨m, hm⟩ := exists_mul_mod_eq_gcd q d hq
  set g := Nat.gcd q d
  have hstep : ∀ (i : ℕ) (hi : i < q),
      X[i]'(by omega) = X[(i + g) % q]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ hq) hqX) := by
    intro i hi
    have h1 := hiter m i hi
    have hmod : (i + m * d) % q = (i + g) % q := by
      rw [Nat.add_mod, hm, ← Nat.add_mod]
    simpa [hmod] using h1
  intro j hj
  have hj_mod : j % q < q := Nat.mod_lt j hq
  have h1 : X[j]'(by omega) = X[j % q]'(by omega) :=
    isPeriod_getElem_mod hper_q (by omega) (by omega) (by rw [Nat.mod_mod])
  have h2 := hstep (j % q) hj_mod
  have hmod2 : (j % q + g) % q = (j + g) % q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h3 : X[(j + g) % q]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ hq) hqX) = X[j + g]'hj :=
    isPeriod_getElem_mod hper_q (Nat.lt_of_lt_of_le (Nat.mod_lt _ hq) hqX) hj (by rw [Nat.mod_mod])
  rw [h1, h2]
  simpa [hmod2] using h3

/-- Sharp Three Squares Lemma (Crochemore–Rytter 1995; repair of Lemma `\label{lem:3sq}`,
`main.tex:195-197`): if `U` has square prefixes `X²`, `Y²`, `Z²` with `X` primitive and
`|X| < |Y| < |Z|`, then `|X| + |Y| ≤ |Z|`. -/
theorem three_squares_lemma {U X Y Z : List α}
    (hXprim : IsPrimitive X)
    (hX : (X ++ X) <+: U) (hY : (Y ++ Y) <+: U) (hZ : (Z ++ Z) <+: U)
    (hXY : X.length < Y.length) (hYZ : Y.length < Z.length) :
    X.length + Y.length ≤ Z.length := by
  by_contra hlt_not
  have hz_lt : Z.length < X.length + Y.length := Nat.lt_of_not_ge hlt_not
  set x := X.length
  set y := Y.length
  set z := Z.length
  set p := z - y
  have hx_pos : 0 < x := hXprim.1
  have hp_pos : 0 < p := by omega
  have hp_lt_x : p < x := by omega
  have hper_Yp : IsPeriod Y p := square_prefix_period hY hZ hYZ
  have hX_pref_U : X <+: U := (List.prefix_append X X).trans hX
  have hY_pref_U : Y <+: U := (List.prefix_append Y Y).trans hY
  have hX_pref_Y : X <+: Y := prefix_of_prefix_of_length_le hX_pref_U hY_pref_U hXY.le
  have hper_Xp : IsPeriod X p := by
    rw [List.prefix_iff_eq_take.mp hX_pref_Y]
    exact isPeriod_take hper_Yp
  have hcontradict : ∀ g : ℕ, 0 < g → g < x → g ∣ x → IsPeriod X g → False := fun g hg1 hg2 hd hpg ↦
    (isPrimitive_iff_no_proper_dvd_period.mp hXprim).2 g hg1 hg2 hd hpg
  by_cases h2x : 2 * x ≤ y
  · have hXX_pref_Y : (X ++ X) <+: Y :=
      prefix_of_prefix_of_length_le hX hY_pref_U (by simp; omega)
    have hper_XXp : IsPeriod (X ++ X) p := by
      rw [List.prefix_iff_eq_take.mp hXX_pref_Y]
      exact isPeriod_take hper_Yp
    have hper_XXx : IsPeriod (X ++ X) x := by
      simpa [wordPow_two] using isPeriod_wordPow X 2
    have hper_XXg : IsPeriod (X ++ X) (Nat.gcd x p) :=
      fine_and_wilf hx_pos hp_pos (by simp; omega) hper_XXx hper_XXp
    have hper_Xg : IsPeriod X (Nat.gcd x p) := by
      have htake : (X ++ X).take x = X := by simp [x]
      rw [← htake]
      exact isPeriod_take hper_XXg
    exact hcontradict (Nat.gcd x p) (Nat.gcd_pos_of_pos_left p hx_pos)
      (Nat.lt_of_le_of_lt (Nat.gcd_le_right x hp_pos) hp_lt_x)
      (Nat.gcd_dvd_left x p) hper_Xg
  · have hy_lt_2x : y < 2 * x := Nat.lt_of_not_ge h2x
    have hY_pref_XX : Y <+: (X ++ X) :=
      prefix_of_prefix_of_length_le hY_pref_U hX (by simp; omega)
    have hper_Yx : IsPeriod Y x := by
      rw [List.prefix_iff_eq_take.mp hY_pref_XX]
      exact isPeriod_take (by simpa [wordPow_two] using isPeriod_wordPow X 2)
    by_cases hxp_le : x + p ≤ y
    · have hper_Yg : IsPeriod Y (Nat.gcd x p) :=
        fine_and_wilf hx_pos hp_pos hxp_le hper_Yx hper_Yp
      have hper_Xg : IsPeriod X (Nat.gcd x p) := by
        rw [List.prefix_iff_eq_take.mp hX_pref_Y]
        exact isPeriod_take hper_Yg
      exact hcontradict (Nat.gcd x p) (Nat.gcd_pos_of_pos_left p hx_pos)
        (Nat.lt_of_le_of_lt (Nat.gcd_le_right x hp_pos) hp_lt_x)
        (Nat.gcd_dvd_left x p) hper_Xg
    · have hy_lt_xp : y < x + p := Nat.lt_of_not_ge hxp_le
      set q := y - x
      have hq_pos : 0 < q := by omega
      have hper_Xq : IsPeriod X q := square_prefix_period hX hY hXY
      have hshift : ∀ i, i < q →
          ∀ (h1 : i < x) (h2 : (i + (x - p)) % q < x),
          X[i]'h1 = X[(i + (x - p)) % q]'h2 := by
        intro i hi h1 h2
        have hi_Y : X[i]'h1 = Y[i]'(by omega) := List.IsPrefix.getElem hX_pref_Y h1
        have hYx := hper_Yx i (by omega)
        have hYp := hper_Yp (i + (x - p)) (by omega)
        have hYp' : Y[i + (x - p)]'(by omega) = Y[i + x]'(by omega) := by
          simpa [show i + (x - p) + p = i + x by omega] using hYp
        have hixp_lt : i + (x - p) < x := by omega
        have hXY_back : X[i + (x - p)]'hixp_lt = Y[i + (x - p)]'(by omega) :=
          List.IsPrefix.getElem hX_pref_Y hixp_lt
        have hmod := isPeriod_getElem_mod hper_Xq hixp_lt h2 (by rw [Nat.mod_mod])
        rw [hi_Y, hYx, ← hYp', ← hXY_back, hmod]
      set g := Nat.gcd q (x - p)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (x - p) hq_pos
      have hg_le : g ≤ x - p := Nat.gcd_le_right q (by omega)
      have hper_Xg : IsPeriod X g := periodic_of_mod_shift hq_pos hper_Xq hshift (by omega)
      set h := Nat.gcd g p
      have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left p hg_pos
      have hper_Xh : IsPeriod X h := fine_and_wilf hg_pos hp_pos (by omega) hper_Xg hper_Xp
      have hh_dvd_x : h ∣ x := by
        have h1 : h ∣ x - p := (Nat.gcd_dvd_left g p).trans (Nat.gcd_dvd_right q (x - p))
        have h2 : h ∣ p := Nat.gcd_dvd_right g p
        have h3 : h ∣ (x - p) + p := Nat.dvd_add h1 h2
        simpa [Nat.sub_add_cancel hp_lt_x.le] using h3
      have hh_lt_x : h < x := Nat.lt_of_le_of_lt (Nat.gcd_le_right g hp_pos) hp_lt_x
      exact hcontradict h hh_pos hh_lt_x hh_dvd_x hper_Xh

/-- The sorted list of all half-lengths `j` of primitively rooted square prefixes of `T`. -/
@[expose] def primSquarePrefixHalves [DecidableEq α] (T : List α) : List ℕ :=
  (List.range (T.length + 1)).filter fun j ↦ decide (IsPrimSquarePrefixHalf T j)

theorem mem_primSquarePrefixHalves [DecidableEq α] {T : List α} {j : ℕ} :
    j ∈ primSquarePrefixHalves T ↔ IsPrimSquarePrefixHalf T j := by
  simp only [primSquarePrefixHalves, List.mem_filter, List.mem_range, decide_eq_true_eq,
    and_iff_right_iff_imp]
  intro h
  have := h.2.1
  omega

theorem primSquarePrefixHalves_sorted [DecidableEq α] (T : List α) :
    (primSquarePrefixHalves T).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

theorem primSquarePrefixHalves_fib_step [DecidableEq α] (T : List α) {i : ℕ}
    (hi : i + 2 < (primSquarePrefixHalves T).length) :
    (primSquarePrefixHalves T)[i] + (primSquarePrefixHalves T)[i + 1] ≤
      (primSquarePrefixHalves T)[i + 2] := by
  set L := primSquarePrefixHalves T
  change L[i] + L[i + 1] ≤ L[i + 2]
  have h0 : IsPrimSquarePrefixHalf T L[i] :=
    mem_primSquarePrefixHalves.mp (List.getElem_mem (l := L) _)
  have h1 : IsPrimSquarePrefixHalf T L[i + 1] :=
    mem_primSquarePrefixHalves.mp (List.getElem_mem (l := L) _)
  have h2 : IsPrimSquarePrefixHalf T L[i + 2] :=
    mem_primSquarePrefixHalves.mp (List.getElem_mem (l := L) _)
  have hsort : L.Pairwise (· < ·) := primSquarePrefixHalves_sorted T
  have hlt01 : L[i] < L[i + 1] := List.pairwise_iff_getElem.mp hsort i (i + 1) _ _ (by omega)
  have hlt12 : L[i + 1] < L[i + 2] :=
    List.pairwise_iff_getElem.mp hsort (i + 1) (i + 2) _ _ (by omega)
  have hlen0 : (T.take L[i]).length = L[i] := List.length_take_of_le (by have := h0.2.1; omega)
  have hlen1 : (T.take L[i + 1]).length = L[i + 1] :=
    List.length_take_of_le (by have := h1.2.1; omega)
  have hlen2 : (T.take L[i + 2]).length = L[i + 2] :=
    List.length_take_of_le (by have := h2.2.1; omega)
  have h := three_squares_lemma h0.2.2.1
    (h0.2.2.2 ▸ List.take_prefix (2 * L[i]) T)
    (h1.2.2.2 ▸ List.take_prefix (2 * L[i + 1]) T)
    (h2.2.2.2 ▸ List.take_prefix (2 * L[i + 2]) T)
    (by omega) (by omega)
  omega

theorem primSquarePrefixHalves_double_step [DecidableEq α] (T : List α) {i : ℕ}
    (hi : i + 2 < (primSquarePrefixHalves T).length) :
    2 * (primSquarePrefixHalves T)[i] ≤ (primSquarePrefixHalves T)[i + 2] := by
  have hfib := primSquarePrefixHalves_fib_step T hi
  have hsort := primSquarePrefixHalves_sorted T
  have hlt : (primSquarePrefixHalves T)[i] < (primSquarePrefixHalves T)[i + 1] :=
    List.pairwise_iff_getElem.mp hsort i (i + 1) _ _ (by omega)
  omega

private theorem two_pow_le_getElem_of_double_step {L : List ℕ}
    (hpos : ∀ i (hi : i < L.length), 1 ≤ L[i])
    (hstep : ∀ i (hi : i + 2 < L.length), 2 * L[i] ≤ L[i + 2]) :
    ∀ k (hk : k < L.length), 2 ^ (k / 2) ≤ L[k] := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hk2 : k < 2
    · have : k / 2 = 0 := by omega
      rw [this, Nat.pow_zero]
      exact hpos k hk
    · have hprev := ih (k - 2) (by omega) (by omega)
      have hst := hstep (k - 2) (by omega)
      have hdiv : k / 2 = (k - 2) / 2 + 1 := by omega
      rw [hdiv, Nat.pow_succ, Nat.mul_comm]
      have heq : k - 2 + 2 = k := by omega
      calc 2 * 2 ^ ((k - 2) / 2)
          ≤ 2 * L[k - 2]'(by omega) := Nat.mul_le_mul_left 2 hprev
        _ ≤ L[k - 2 + 2]'(by omega) := hst
        _ = L[k]'hk := by congr 1

/-- Every string of length `n` has at most `2 * Nat.log 2 n + 2` primitively rooted square
prefixes (in particular, `O(log n)`). -/
theorem primSquarePrefixHalves_length_le [DecidableEq α] (T : List α) :
    (primSquarePrefixHalves T).length ≤ 2 * Nat.log 2 T.length + 2 := by
  set L := primSquarePrefixHalves T
  by_cases hlen : L.length = 0
  · omega
  · have hpos : ∀ i (hi : i < L.length), 1 ≤ L[i] := fun i hi ↦
      (mem_primSquarePrefixHalves.mp (List.getElem_mem hi)).1
    have hpow := two_pow_le_getElem_of_double_step hpos
      (fun i hi ↦ primSquarePrefixHalves_double_step T hi) (L.length - 1) (by omega)
    have hlast := (mem_primSquarePrefixHalves.mp
      (List.getElem_mem (show L.length - 1 < L.length by omega))).2.1
    have hlt_pow : T.length < 2 ^ (Nat.log 2 T.length + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) T.length
    have h2 : 2 ^ ((L.length - 1) / 2 + 1) ≤ T.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hlog : (L.length - 1) / 2 + 1 < Nat.log 2 T.length + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt h2 hlt_pow)
    omega

/-- Reciprocal-sum bound for geometrically doubling sequences: if `L` satisfies `2 * L[i] ≤ L[i+2]`
and every element of `L` is `≥ m > 0`, then `∑_{j ∈ L} (N / j) ≤ 4 * N / m`. -/
theorem sum_div_le_of_double_step {L : List ℕ} {N m : ℕ} (hm : 0 < m)
    (hge : ∀ i (hi : i < L.length), m ≤ L[i])
    (hstep : ∀ i (hi : i + 2 < L.length), 2 * L[i] ≤ L[i + 2]) :
    (L.map fun j ↦ N / j).sum ≤ 4 * N / m := by
  have hbound : ∀ k (hk : k < L.length), 2 ^ (k / 2) * m ≤ L[k] := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hk2 : k < 2
      · have : k / 2 = 0 := by omega
        rw [this, Nat.pow_zero, Nat.one_mul]
        exact hge k hk
      · have hprev := ih (k - 2) (by omega) (by omega)
        have hst := hstep (k - 2) (by omega)
        have hdiv : k / 2 = (k - 2) / 2 + 1 := by omega
        rw [hdiv, Nat.pow_succ]
        have heq : k - 2 + 2 = k := by omega
        calc 2 ^ ((k - 2) / 2) * 2 * m
            = 2 * (2 ^ ((k - 2) / 2) * m) := by ring
          _ ≤ 2 * L[k - 2]'(by omega) := Nat.mul_le_mul_left 2 hprev
          _ ≤ L[k - 2 + 2]'(by omega) := hst
          _ = L[k]'hk := by congr 1
  have hterm : ∀ k (hk : k < L.length), N / L[k] ≤ (N / m) / 2 ^ (k / 2) := by
    intro k hk
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    exact Nat.div_le_div_left (hbound k hk) (Nat.mul_pos (Nat.two_pow_pos _) hm)
  have hsum_le : (L.map fun j ↦ N / j).sum ≤
      ((List.range L.length).map fun k ↦ (N / m) / 2 ^ (k / 2)).sum := by
    have hL : L.map (fun j ↦ N / j) =
        (List.finRange L.length).map (fun i ↦ N / L[i.val]) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    have hR : (List.range L.length).map (fun k ↦ (N / m) / 2 ^ (k / 2)) =
        (List.finRange L.length).map (fun i ↦ (N / m) / 2 ^ (i.val / 2)) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    rw [hL, hR]
    exact List.sum_le_sum fun i _ ↦ hterm i.val i.isLt
  have hgeo : ∀ (A t : ℕ), ((List.range t).map fun k ↦ A / 2 ^ k).sum ≤ 2 * A := by
    intro A t
    induction t generalizing A with
    | zero => simp
    | succ t ih =>
      have hshift : (List.range (t + 1)).map (fun k ↦ A / 2 ^ k) =
          A :: (List.range t).map (fun k ↦ (A / 2) / 2 ^ k) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.pow_zero, Nat.div_one, List.cons.injEq, true_and]
        refine List.map_congr_left fun k _ ↦ ?_
        simp only [Function.comp_apply, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hshift, List.sum_cons]
      have := ih (A / 2)
      omega
  have hpair_even : ∀ (A r : ℕ),
      ((List.range (2 * r)).map fun k ↦ A / 2 ^ (k / 2)).sum =
      2 * ((List.range r).map fun j ↦ A / 2 ^ j).sum := by
    intro A r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega,
        List.range_succ, List.range_succ, List.map_append, List.map_append,
        List.sum_append, List.sum_append, List.map_singleton, List.map_singleton,
        List.sum_singleton, List.sum_singleton, ih, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      have h1 : (2 * r) / 2 = r := by omega
      have h2 : (2 * r + 1) / 2 = r := by omega
      rw [h1, h2]
      omega
  have hrange_mono : ∀ (f : ℕ → ℕ) {a b : ℕ}, a ≤ b →
      ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
    intro f a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, List.map_append, List.sum_append]
      exact (ih (Nat.le_add_right a k)).trans (Nat.le_add_right _ _)
  have hpair : ∀ (A t : ℕ),
      ((List.range t).map fun k ↦ A / 2 ^ (k / 2)).sum ≤ 4 * A := by
    intro A t
    calc ((List.range t).map fun k ↦ A / 2 ^ (k / 2)).sum
        ≤ ((List.range (2 * ((t + 1) / 2))).map fun k ↦ A / 2 ^ (k / 2)).sum :=
          hrange_mono _ (by omega)
      _ = 2 * ((List.range ((t + 1) / 2)).map fun j ↦ A / 2 ^ j).sum := hpair_even A _
      _ ≤ 2 * (2 * A) := Nat.mul_le_mul_left 2 (hgeo A _)
      _ = 4 * A := by ring
  have h4 : 4 * (N / m) ≤ 4 * N / m := by
    rw [Nat.le_div_iff_mul_le hm]
    calc 4 * (N / m) * m = 4 * (N / m * m) := by ring
      _ ≤ 4 * N := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self N m)
  exact hsum_le.trans ((hpair (N / m) L.length).trans h4)

end Papers.arxiv_2409_14559

end

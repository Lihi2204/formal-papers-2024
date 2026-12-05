module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17947.PeriodicTwistings
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Torus Arithmetic, Finite-Rectangle Planar Duality, and Pinning Lemma

This module provides the combinatorial infrastructure needed to formalize the torus
`t`-virtual cordon theory (Section 6.1) and roadblock lower bound (Section 6.2 & Appendix D)
of `arXiv:2407.17947` completely unconditionally under standard Lean axioms:

- **Torus arithmetic & CRT**: modular circular distance `torDist J a b` on `ℕ`, triangle
  inequality, antipodal end-distance lower bound, divisibility-zero criterion, pairwise-coprime
  Chinese Remainder Theorem over `Finset`, and the short-circuiting `O(k²)`-radius **Pinning
  Lemma** (`pinning_bound`) for sequences of bounded-diameter cordons with revisited pinned rows.
- **Finite-rectangle planar duality** (`rect_path_or_king_walk`): on any finite `h × w` grid with
  blocked predicate `B`, either there is a 4-neighbor unblocked path from column `0` to column
  `w - 1`, or there is a vertex-distinct (`Nodup`) 8-neighbor (king-connected) blocked walk from
  row `0` to row `h - 1`. Proved completely from first principles via the handshaking lemma on the
  dual corner graph.

## Main definitions

- `Papers.arxiv_2407_17947.torDist`
- `Papers.arxiv_2407_17947.RectAdj`, `Papers.arxiv_2407_17947.RectPath`
- `Papers.arxiv_2407_17947.KingAdj`, `Papers.arxiv_2407_17947.IsKingWalk`

## Main results

- `Papers.arxiv_2407_17947.torDist_antipodal`, `Papers.arxiv_2407_17947.exists_crt_finset`
- `Papers.arxiv_2407_17947.pinning_bound`
- `Papers.arxiv_2407_17947.rect_path_or_king_walk`
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Torus circular distance, CRT, and the Pinning Lemma -/

section TorusArithmetic

/-- Circular (torus) distance between `a` and `b` modulo `J` (on `ℕ`). -/
def torDist (J a b : ℕ) : ℕ :=
  min ((a % J + J - b % J) % J) ((b % J + J - a % J) % J)

/-- `torDist` is symmetric. -/
theorem torDist_comm (J a b : ℕ) : torDist J a b = torDist J b a :=
  min_comm _ _

/-- `torDist J a a = 0`. -/
@[simp] theorem torDist_self (J a : ℕ) : torDist J a a = 0 := by
  unfold torDist
  have : a % J + J - a % J = J := by omega
  rw [this, Nat.mod_self, min_self]

/-- `torDist` depends only on `a % J`. -/
@[simp] theorem torDist_mod_left (J a b : ℕ) : torDist J (a % J) b = torDist J a b := by
  simp [torDist]

/-- `torDist` depends only on `b % J`. -/
@[simp] theorem torDist_mod_right (J a b : ℕ) : torDist J a (b % J) = torDist J a b := by
  simp [torDist]

/-- Helper: cyclic forward step `(x + J - y) % J` for `x, y < J`. -/
private theorem cyc_sub_lt {J x y : ℕ} (hx : x < J) (hy : y < J) :
    (x + J - y) % J = if y ≤ x then x - y else x + J - y := by
  split_ifs with h
  · have : x + J - y = (x - y) + J := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Explicit formula for `torDist J a b` in terms of `a % J` and `b % J`. -/
theorem torDist_eq_min_abs {J a b : ℕ} (hJ : 0 < J) :
    torDist J a b =
      if b % J ≤ a % J then min (a % J - b % J) (b % J + J - a % J)
      else min (a % J + J - b % J) (b % J - a % J) := by
  have ha := Nat.mod_lt a hJ
  have hb := Nat.mod_lt b hJ
  unfold torDist
  rw [cyc_sub_lt ha hb, cyc_sub_lt hb ha]
  by_cases h1 : b % J ≤ a % J
  · by_cases h2 : a % J ≤ b % J
    · have heq : a % J = b % J := le_antisymm h2 h1
      simp [heq]
    · simp [h1, h2]
  · have h2 : a % J ≤ b % J := by omega
    simp [h1, h2]

/-- `torDist J a b = 0 ↔ a % J = b % J` (for `J > 0`). -/
theorem torDist_eq_zero_iff {J a b : ℕ} (hJ : 0 < J) :
    torDist J a b = 0 ↔ a % J = b % J := by
  rw [torDist_eq_min_abs hJ]
  have ha := Nat.mod_lt a hJ
  have hb := Nat.mod_lt b hJ
  split_ifs <;> omega

/-- Triangle inequality for `torDist`. -/
theorem torDist_triangle {J : ℕ} (hJ : 0 < J) (a b c : ℕ) :
    torDist J a c ≤ torDist J a b + torDist J b c := by
  rw [torDist_eq_min_abs hJ, torDist_eq_min_abs hJ, torDist_eq_min_abs hJ]
  have ha := Nat.mod_lt a hJ
  have hb := Nat.mod_lt b hJ
  have hc := Nat.mod_lt c hJ
  split_ifs <;> omega

/-- `torDist J a b ≤ b - a` whenever `a ≤ b`. -/
theorem torDist_le_sub {J a b : ℕ} (hJ : 0 < J) (hab : a ≤ b) :
    torDist J a b ≤ b - a := by
  have hstep : ∀ d : ℕ, torDist J a (a + d) ≤ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : torDist J (a + d) (a + d + 1) ≤ 1 := by
        rw [torDist_eq_min_abs hJ]
        have hlt := Nat.mod_lt (a + d) hJ
        by_cases hwrap : (a + d) % J + 1 < J
        · have hmod : (a + d + 1) % J = (a + d) % J + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < J), Nat.mod_eq_of_lt hwrap]
          rw [hmod]; split_ifs <;> omega
        · have hmod : (a + d + 1) % J = 0 := by
            have : (a + d) % J + 1 = J := by omega
            calc (a + d + 1) % J = ((a + d) % J + 1) % J := (Nat.mod_add_mod _ _ _).symm
              _ = J % J := by rw [this]
              _ = 0 := Nat.mod_self J
          rw [hmod]; split_ifs <;> omega
      have htri := torDist_triangle hJ a (a + d) (a + (d + 1))
      have h1' : torDist J (a + d) (a + (d + 1)) ≤ 1 := by simpa [Nat.add_assoc] using h1
      omega
  have := hstep (b - a)
  rwa [Nat.add_sub_of_le hab] at this

/-- Translation invariance of `torDist`. -/
theorem torDist_add_const {J : ℕ} (hJ : 0 < J) (a b d : ℕ) :
    torDist J (a + d) (b + d) = torDist J a b := by
  have h1 : ∀ x y : ℕ, ((x + d) % J + J - (y + d) % J) % J = (x % J + J - y % J) % J := by
    intro x y
    have hx := Nat.mod_lt x hJ
    have hy := Nat.mod_lt y hJ
    have hd := Nat.mod_lt d hJ
    have hxd : (x + d) % J = if x % J + d % J < J then x % J + d % J else x % J + d % J - J := by
      rw [Nat.add_mod]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : x % J + d % J = (x % J + d % J - J) + J := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hyd : (y + d) % J = if y % J + d % J < J then y % J + d % J else y % J + d % J - J := by
      rw [Nat.add_mod]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : y % J + d % J = (y % J + d % J - J) + J := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [cyc_sub_lt (Nat.mod_lt _ hJ) (Nat.mod_lt _ hJ), cyc_sub_lt hx hy, hxd, hyd]
    split_ifs <;> omega
  unfold torDist
  rw [h1 a b, h1 b a]

/-- Antipodal end-distance lemma: on a circle of length `2 * L`, every point `x` is at distance at
least `L / 2` from at least one of the antipodal points `0` and `L`. -/
theorem torDist_antipodal {L : ℕ} (hL : 0 < L) (x : ℕ) :
    L / 2 ≤ max (torDist (2 * L) x 0) (torDist (2 * L) x L) := by
  have h2L : 0 < 2 * L := by omega
  rw [torDist_eq_min_abs h2L, torDist_eq_min_abs h2L]
  have hx := Nat.mod_lt x h2L
  have h0 : 0 % (2 * L) = 0 := Nat.zero_mod _
  have hLm : L % (2 * L) = L := Nat.mod_eq_of_lt (by omega)
  rw [h0, hLm]
  split_ifs <;> omega

/-- If `d ∣ J` and `a ≡ b (mod d)` and `torDist J a b < d`, then `a ≡ b (mod J)`. -/
theorem torDist_eq_zero_of_dvd_and_lt {J d a b : ℕ} (hJ : 0 < J) (hd : 0 < d) (hdvd : d ∣ J)
    (hmod : a % d = b % d) (hlt : torDist J a b < d) : a % J = b % J := by
  rw [← torDist_eq_zero_iff hJ]
  have ha : (a % J) % d = a % d := Nat.mod_mod_of_dvd a hdvd
  have hb : (b % J) % d = b % d := Nat.mod_mod_of_dvd b hdvd
  have hab : (a % J) % d = (b % J) % d := ha.trans (hmod.trans hb.symm)
  have hdiv_step : ∀ x y : ℕ, x < J → y < J → x % d = y % d → d ∣ (x + J - y) % J := by
    intro x y hx hy hxy
    rw [cyc_sub_lt hx hy]
    split_ifs with h
    · have : (x - y) % d = 0 := by
        have h1 := Nat.div_add_mod x d
        have h2 := Nat.div_add_mod y d
        have hle : y / d ≤ x / d := Nat.div_le_div_right h
        have hsub : x - y = d * (x / d - y / d) := by
          rw [Nat.mul_sub]; omega
        rw [hsub, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    · obtain ⟨q, hq⟩ := hdvd
      have h1 := Nat.div_add_mod x d
      have h2 := Nat.div_add_mod y d
      have hsub : x + J - y = d * (x / d + q - y / d) := by
        have hle : y / d ≤ x / d + q := by
          have : y < x + J := by omega
          have : y / d ≤ (x + J) / d := Nat.div_le_div_right (le_of_lt this)
          have hadd : (x + J) / d = x / d + q := by
            rw [hq, mul_comm d q, Nat.add_mul_div_right _ _ hd]
          omega
        rw [Nat.mul_sub, Nat.mul_add]
        omega
      exact ⟨x / d + q - y / d, hsub⟩
  have h1 : d ∣ (a % J + J - b % J) % J := hdiv_step _ _ (Nat.mod_lt a hJ) (Nat.mod_lt b hJ) hab
  have h2 : d ∣ (b % J + J - a % J) % J :=
    hdiv_step _ _ (Nat.mod_lt b hJ) (Nat.mod_lt a hJ) hab.symm
  have hdvd_min : d ∣ torDist J a b := by
    unfold torDist
    by_cases hle : (a % J + J - b % J) % J ≤ (b % J + J - a % J) % J
    · rwa [min_eq_left hle]
    · rwa [min_eq_right (le_of_not_ge hle)]
  exact Nat.eq_zero_of_dvd_of_lt hdvd_min hlt

/-- Circular difference bound: `torDist J ((a%J + J - a'%J)%J) ((b%J + J - b'%J)%J) ≤ torDist J a b
+ torDist J a' b'`. -/
theorem torDist_sub_le {J : ℕ} (hJ : 0 < J) (a a' b b' : ℕ) :
    torDist J ((a % J + J - a' % J) % J) ((b % J + J - b' % J) % J) ≤
      torDist J a b + torDist J a' b' := by
  have ha := Nat.mod_lt a hJ
  have ha' := Nat.mod_lt a' hJ
  have hb := Nat.mod_lt b hJ
  have hb' := Nat.mod_lt b' hJ
  have h1 : torDist J ((a % J + J - a' % J) % J) ((b % J + J - a' % J) % J) = torDist J a b := by
    have hshift : ∀ x : ℕ, x < J → (x + J - a' % J) % J = (x + (J - a' % J)) % J := fun x _ ↦ by
      congr 1; omega
    rw [hshift _ ha, hshift _ hb, torDist_mod_left, torDist_mod_right, torDist_add_const hJ,
      torDist_mod_left, torDist_mod_right]
  have h2 : torDist J ((b % J + J - a' % J) % J) ((b % J + J - b' % J) % J) =
      torDist J a' b' := by
    rw [torDist_eq_min_abs hJ, torDist_eq_min_abs hJ]
    rw [Nat.mod_mod, Nat.mod_mod, cyc_sub_lt hb ha', cyc_sub_lt hb hb']
    split_ifs <;> omega
  calc torDist J ((a % J + J - a' % J) % J) ((b % J + J - b' % J) % J)
      ≤ torDist J ((a % J + J - a' % J) % J) ((b % J + J - a' % J) % J) +
        torDist J ((b % J + J - a' % J) % J) ((b % J + J - b' % J) % J) :=
          torDist_triangle hJ _ _ _
    _ = torDist J a b + torDist J a' b' := by rw [h1, h2]

/-- If pairwise coprime moduli `m i` (`i ∈ s`) all divide `n`, then their product divides `n`. -/
theorem prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j))
    (hdvd : ∀ i ∈ s, m i ∣ n) : (∏ i ∈ s, m i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop_a : Nat.Coprime (m a) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ has (h ▸ hi))
    have hdvd_s : (∏ i ∈ s, m i) ∣ n :=
      ih (fun i hi j hj hne ↦
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self _ _)) hdvd_s

/-- Pairwise-coprime Chinese Remainder Theorem over a `Finset`: for any pairwise coprime family
`m : ι → ℕ` on `s` and remainders `a : ι → ℕ`, there exists `x : ℕ` with `x % m i = a i % m i`
for all `i ∈ s`. -/
theorem exists_crt_finset {ι : Type*} (s : Finset ι)
    (m a : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, ∀ i ∈ s, x % m i = a i % m i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert u s hus ih =>
    obtain ⟨x₀, hx₀⟩ := ih fun i hi j hj hne ↦
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    have hcop_u : Nat.Coprime (m u) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop u (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ hus (h ▸ hi))
    let sol := Nat.chineseRemainder hcop_u (a u) x₀
    refine ⟨sol.val, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · exact sol.property.1
    · have hmodP : sol.val % (∏ j ∈ s, m j) = x₀ % (∏ j ∈ s, m j) := sol.property.2
      have hdvd : m i ∣ ∏ j ∈ s, m j := Finset.dvd_prod_of_mem m hi'
      calc sol.val % m i
          = (sol.val % (∏ j ∈ s, m j)) % m i := (Nat.mod_mod_of_dvd _ hdvd).symm
        _ = (x₀ % (∏ j ∈ s, m j)) % m i := by rw [hmodP]
        _ = x₀ % m i := Nat.mod_mod_of_dvd _ hdvd
        _ = a i % m i := hx₀ i hi'

/-- **Short-Circuiting Pinning Lemma**:
Let `y 0, ..., y m : Fin k → ℕ` be a sequence of `k`-row coordinate vectors mod `J` such that:
1. Every `y i` has circular diameter `≤ D`,
2. Adjacent steps satisfy `torDist J (y i r) (y (i + 1) r) ≤ 2 * D`,
3. Each step `i ≤ m` has a pinned row `rPin i : Fin k` with
   `y i (rPin i) % P (rPin i) = a (rPin i) % P (rPin i)`,
4. Every modulus `P r` divides `J` and satisfies `6 * k * D < P r`.
Then for ALL `i ≤ m` and ALL `r : Fin k`, `torDist J (y 0 r) (y i r) ≤ (3 * k - 1) * D`!

This unconditionally closes the `O(k²)` drift bound for **Claim `clm:only-constant-rows-per-round`**
across arbitrarily many consecutive blocking moves in one round. -/
theorem pinning_bound {k J D m : ℕ} (hk : 1 ≤ k) (hJ : 0 < J)
    (P a : Fin k → ℕ)
    (hPdvd : ∀ r, P r ∣ J)
    (hPlarge : ∀ r, 6 * k * D < P r)
    (y : ℕ → Fin k → ℕ)
    (rPin : ℕ → Fin k)
    (hdiam : ∀ i ≤ m, ∀ r₁ r₂ : Fin k, torDist J (y i r₁) (y i r₂) ≤ D)
    (hstep : ∀ i < m, ∀ r : Fin k, torDist J (y i r) (y (i + 1) r) ≤ 2 * D)
    (hpin : ∀ i ≤ m, y i (rPin i) % P (rPin i) = a (rPin i) % P (rPin i)) :
    ∀ i ≤ m, ∀ r : Fin k, torDist J (y 0 r) (y i r) ≤ (3 * k - 1) * D := by
  classical
  -- Visited pinned rows up to step `n`
  let V : ℕ → Finset (Fin k) := fun n ↦ (Finset.range (n + 1)).image rPin
  have hV_card_le : ∀ n, (V n).card ≤ k := fun n ↦ by
    calc (V n).card ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_le_card (Finset.subset_univ _)
      _ = k := Fintype.card_fin k
  have hV_pos : ∀ n, 1 ≤ (V n).card := fun n ↦
    Finset.card_pos.2 ⟨rPin 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ _), rfl⟩⟩
  -- Strong invariant on `n ≤ m`: every `i ≤ n` matches its earliest visit `j ≤ i` at `rPin i`,
  -- and `torDist J (y 0 (rPin 0)) (y i (rPin i)) ≤ 3 * D * ((V i).card - 1)`.
  have hinv : ∀ n ≤ m, ∀ i ≤ n,
      (∃ j ≤ i, rPin j = rPin i ∧ y i (rPin i) % J = y j (rPin j) % J ∧
        torDist J (y 0 (rPin 0)) (y i (rPin i)) ≤ 3 * D * ((V j).card - 1)) := by
    intro n
    induction n with
    | zero =>
      intro _ i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      exact ⟨0, le_rfl, rfl, rfl, by simp⟩
    | succ n ih =>
      intro hn i hi
      by_cases hil : i ≤ n
      · exact ih (by omega) i hil
      · have hieq : i = n + 1 := by omega
        subst hieq
        have hstep_pin : torDist J (y n (rPin n)) (y (n + 1) (rPin (n + 1))) ≤ 3 * D := by
          calc torDist J (y n (rPin n)) (y (n + 1) (rPin (n + 1)))
              ≤ torDist J (y n (rPin n)) (y n (rPin (n + 1))) +
                torDist J (y n (rPin (n + 1))) (y (n + 1) (rPin (n + 1))) :=
                torDist_triangle hJ _ _ _
            _ ≤ D + 2 * D := Nat.add_le_add (hdiam n (by omega) _ _) (hstep n (by omega) _)
            _ = 3 * D := by ring
        obtain ⟨jn, hjn_le, _, _, hjn_dist⟩ := ih (by omega) n le_rfl
        have hjn_le_k : (V jn).card - 1 ≤ k - 1 := by have := hV_card_le jn; omega
        by_cases hseen : ∃ j ≤ n, rPin j = rPin (n + 1)
        · -- Revisited pinned row `rPin (n + 1) = rPin j`: short-circuit!
          obtain ⟨j0, hj0_le, hj0_eq⟩ := hseen
          obtain ⟨j, hj_le, hj_eq, hj_mod, hj_dist0⟩ := ih (by omega) j0 hj0_le
          have hj_dist : torDist J (y 0 (rPin 0)) (y j (rPin j)) ≤ 3 * D * ((V j).card - 1) := by
            rwa [← torDist_mod_right, ← hj_mod, torDist_mod_right]
          have hr_eq : rPin j = rPin (n + 1) := hj_eq.trans hj0_eq
          have hj_le_k : (V j).card - 1 ≤ k - 1 := by have := hV_card_le j; omega
          have hdist_jm : torDist J (y j (rPin (n + 1))) (y (n + 1) (rPin (n + 1))) <
              P (rPin (n + 1)) := by
            have h1 : torDist J (y j (rPin j)) (y (n + 1) (rPin (n + 1))) ≤
                torDist J (y j (rPin j)) (y 0 (rPin 0)) +
                torDist J (y 0 (rPin 0)) (y n (rPin n)) +
                torDist J (y n (rPin n)) (y (n + 1) (rPin (n + 1))) := by
              calc torDist J (y j (rPin j)) (y (n + 1) (rPin (n + 1)))
                  ≤ torDist J (y j (rPin j)) (y n (rPin n)) +
                    torDist J (y n (rPin n)) (y (n + 1) (rPin (n + 1))) :=
                    torDist_triangle hJ _ _ _
                _ ≤ (torDist J (y j (rPin j)) (y 0 (rPin 0)) +
                      torDist J (y 0 (rPin 0)) (y n (rPin n))) +
                    torDist J (y n (rPin n)) (y (n + 1) (rPin (n + 1))) :=
                    Nat.add_le_add_right (torDist_triangle hJ _ _ _) _
            rw [torDist_comm J (y j (rPin j)) (y 0 (rPin 0))] at h1
            have h2 : torDist J (y j (rPin j)) (y (n + 1) (rPin (n + 1))) ≤
                3 * D * (k - 1) + 3 * D * (k - 1) + 3 * D := by
              have ha1 : 3 * D * ((V j).card - 1) ≤ 3 * D * (k - 1) :=
                Nat.mul_le_mul_left _ hj_le_k
              have ha2 : 3 * D * ((V jn).card - 1) ≤ 3 * D * (k - 1) :=
                Nat.mul_le_mul_left _ hjn_le_k
              omega
            have h3 : 3 * D * (k - 1) + 3 * D * (k - 1) + 3 * D ≤ 6 * k * D := by
              have hmul : 3 * D * (k - 1) + 3 * D * (k - 1) + 3 * D =
                3 * D * (2 * (k - 1) + 1) := by
                ring
              rw [hmul]
              have : 2 * (k - 1) + 1 ≤ 2 * k := by omega
              calc 3 * D * (2 * (k - 1) + 1) ≤ 3 * D * (2 * k) := Nat.mul_le_mul_left _ this
                _ = 6 * k * D := by ring
            have hPl := hPlarge (rPin (n + 1))
            have hlt_j : torDist J (y j (rPin j)) (y (n + 1) (rPin (n + 1))) <
                P (rPin (n + 1)) := by omega
            rwa [hr_eq] at hlt_j
          have hmod_eq : y (n + 1) (rPin (n + 1)) % P (rPin (n + 1)) =
              y j (rPin (n + 1)) % P (rPin (n + 1)) := by
            rw [hpin (n + 1) hn, ← hr_eq, hpin j (by omega)]
          have hPpos : 0 < P (rPin (n + 1)) := by have := hPlarge (rPin (n + 1)); omega
          have heqJ : y (n + 1) (rPin (n + 1)) % J = y j (rPin (n + 1)) % J :=
            torDist_eq_zero_of_dvd_and_lt hJ hPpos (hPdvd _) hmod_eq
              (by rw [torDist_comm]; exact hdist_jm)
          have heqJ' : y (n + 1) (rPin (n + 1)) % J = y j (rPin j) % J := by
            rwa [hr_eq]
          refine ⟨j, by omega, hr_eq, heqJ', ?_⟩
          rw [← torDist_mod_right, heqJ', torDist_mod_right]
          exact hj_dist
        · -- Brand-new pinned row `rPin (n + 1) ∉ V n`: `|V (n + 1)| = |V n| + 1 ≥ |V jn| + 1`!
          push Not at hseen
          have hnotMem : rPin (n + 1) ∉ V n := by
            simp only [V, Finset.mem_image, Finset.mem_range]
            rintro ⟨j, hj, heq⟩
            exact hseen j (by omega) heq
          have hV_succ : V (n + 1) = insert (rPin (n + 1)) (V n) := by
            ext r
            simp only [V, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩
              by_cases hje : j = n + 1
              · left; rw [hje]
              · right; exact ⟨j, by omega, rfl⟩
            · rintro (rfl | ⟨j, hj, rfl⟩)
              · exact ⟨n + 1, by omega, rfl⟩
              · exact ⟨j, by omega, rfl⟩
          have hcard_succ : (V (n + 1)).card = (V n).card + 1 := by
            rw [hV_succ, Finset.card_insert_of_notMem hnotMem]
          have hV_mono : (V jn).card ≤ (V n).card := by
            apply Finset.card_le_card
            intro r hr
            simp only [V, Finset.mem_image, Finset.mem_range] at hr ⊢
            obtain ⟨t, ht, rfl⟩ := hr
            exact ⟨t, by omega, rfl⟩
          refine ⟨n + 1, le_rfl, rfl, rfl, ?_⟩
          have hpos_jn := hV_pos jn
          have hdist_new : torDist J (y 0 (rPin 0)) (y (n + 1) (rPin (n + 1))) ≤
              3 * D * ((V jn).card - 1) + 3 * D :=
            (torDist_triangle hJ _ (y n (rPin n)) _).trans (Nat.add_le_add hjn_dist hstep_pin)
          have hmul_le : 3 * D * ((V jn).card - 1) + 3 * D ≤ 3 * D * ((V (n + 1)).card - 1) := by
            have : 3 * D * ((V jn).card - 1) + 3 * D = 3 * D * ((V jn).card - 1 + 1) := by ring
            rw [this]
            exact Nat.mul_le_mul_left _ (by omega)
          exact hdist_new.trans hmul_le
  intro i hi r
  obtain ⟨j, _, _, _, hdist_pin⟩ := hinv m le_rfl i hi
  have hj_le_k : (V j).card - 1 ≤ k - 1 := by have := hV_card_le j; omega
  calc torDist J (y 0 r) (y i r)
      ≤ torDist J (y 0 r) (y 0 (rPin 0)) + torDist J (y 0 (rPin 0)) (y i r) :=
        torDist_triangle hJ _ _ _
    _ ≤ torDist J (y 0 r) (y 0 (rPin 0)) +
        (torDist J (y 0 (rPin 0)) (y i (rPin i)) + torDist J (y i (rPin i)) (y i r)) :=
        Nat.add_le_add_left (torDist_triangle hJ _ _ _) _
    _ ≤ D + (3 * D * ((V j).card - 1) + D) :=
        Nat.add_le_add (hdiam 0 (Nat.zero_le _) _ _)
          (Nat.add_le_add hdist_pin (hdiam i hi _ _))
    _ ≤ D + (3 * D * (k - 1) + D) :=
        Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hj_le_k) D) D
    _ = (3 * k - 1) * D := by
        cases k with
        | zero => omega
        | succ k' =>
          have hsub : 3 * (k' + 1) - 1 = 3 * k' + 2 := by omega
          rw [hsub, Nat.add_sub_cancel]; ring

end TorusArithmetic

/-! ### Finite-rectangle planar duality (4-neighbor path vs. king-connected separator) -/

section RectangleDuality

/-- 4-neighbor adjacency on a finite `h × w` rectangle. -/
@[expose] def RectAdj {h w : ℕ} (p q : Fin h × Fin w) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- 8-neighbor (king) adjacency on a finite `h × w` rectangle. -/
@[expose] def KingAdj {h w : ℕ} (p q : Fin h × Fin w) : Prop :=
  p ≠ q ∧
  (p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1) ∧
  (p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1)

/-- Single unblocked 4-neighbor step avoiding `B`. -/
@[expose] def RectStep {h w : ℕ} (B : Fin h → Fin w → Prop) (p q : Fin h × Fin w) : Prop :=
  ¬ B p.1 p.2 ∧ ¬ B q.1 q.2 ∧ RectAdj p q

/-- Reachability by unblocked 4-neighbor steps avoiding `B`. -/
@[expose] def RectPath {h w : ℕ} (B : Fin h → Fin w → Prop) (p q : Fin h × Fin w) : Prop :=
  ¬ B p.1 p.2 ∧ Relation.ReflTransGen (RectStep B) p q

/-- A vertex-distinct (`Nodup`) 4-neighbor unblocked walk from `s` to `t` avoiding `B`. -/
@[expose] def IsRectWalk {h w : ℕ} (B : Fin h → Fin w → Prop) (L : List (Fin h × Fin w))
    (s t : Fin h × Fin w) : Prop :=
  L.Nodup ∧ L.head? = some s ∧ L.getLast? = some t ∧
  (∀ p ∈ L, ¬ B p.1 p.2) ∧ L.IsChain RectAdj

/-- A vertex-distinct (`Nodup`) 8-neighbor (king) blocked walk inside `B` from `s` to `t`. -/
@[expose] def IsKingWalk {h w : ℕ} (B : Fin h → Fin w → Prop) (L : List (Fin h × Fin w))
    (s t : Fin h × Fin w) : Prop :=
  L.Nodup ∧ L.head? = some s ∧ L.getLast? = some t ∧
  (∀ p ∈ L, B p.1 p.2) ∧ L.IsChain KingAdj

/-- Generic shortcutting lemma: if `Relation.ReflTransGen R s t` holds (for a relation `R` on a
type `α`) and `P` holds on `s` and along every `R`-step, then there is a `Nodup` `List α` from `s`
to `t` whose elements all satisfy `P` and whose consecutive pairs satisfy `R` (with `≠`). -/
theorem reflTransGen_to_nodup_walk {α : Type*} {R : α → α → Prop}
    {P : α → Prop} {s t : α} (hs : P s) (hP : ∀ x y, R x y → P y)
    (hreach : Relation.ReflTransGen R s t) :
    ∃ L : List α, L.Nodup ∧ L.head? = some s ∧ L.getLast? = some t ∧
      (∀ x ∈ L, P x) ∧ L.IsChain (fun x y ↦ x ≠ y ∧ R x y) := by
  -- First build a (possibly non-Nodup) list walk by induction on `hreach`.
  have hex : ∃ L : List α, L.head? = some s ∧ L.getLast? = some t ∧
      (∀ x ∈ L, P x) ∧ L.IsChain (fun x y ↦ x = y ∨ R x y) := by
    induction hreach with
    | refl =>
      exact ⟨[s], rfl, rfl, fun x hx ↦ (List.mem_singleton.1 hx) ▸ hs, List.isChain_singleton _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, hhd, hlt, hPL, hch⟩ := ih
      cases L with
      | nil => simp at hhd
      | cons a rest =>
        refine ⟨(a :: rest) ++ [c], by simpa using hhd,
          by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])]; rfl, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.1 hx with hxL | hxc
          · exact hPL x hxL
          · exact (List.mem_singleton.1 hxc) ▸ hP b c hbc
        · rw [List.isChain_append]
          refine ⟨hch, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          rw [hlt, Option.mem_def, Option.some.injEq] at hx
          exact Or.inr (hx.symm ▸ hbc)
  -- Minimize length among all such walks: a shortest walk is `Nodup` and has no `x = y` steps!
  have hmin_exists : ∃ n, ∃ L : List α, L.length = n ∧ L.head? = some s ∧ L.getLast? = some t ∧
      (∀ x ∈ L, P x) ∧ L.IsChain (fun x y ↦ x = y ∨ R x y) :=
    let ⟨L, h1, h2, h3, h4⟩ := hex
    ⟨L.length, L, rfl, h1, h2, h3, h4⟩
  classical
  let n₀ := Nat.find hmin_exists
  obtain ⟨L, hlen, hhd, hlt, hPL, hch⟩ := Nat.find_spec hmin_exists
  have hmin : ∀ L' : List α, L'.head? = some s → L'.getLast? = some t →
      (∀ x ∈ L', P x) → L'.IsChain (fun x y ↦ x = y ∨ R x y) → L.length ≤ L'.length := by
    intro L' h1 h2 h3 h4
    rw [hlen]
    exact Nat.find_min' hmin_exists ⟨L', rfl, h1, h2, h3, h4⟩
  have hnodup : L.Nodup := by
    by_contra hdup
    -- Split `L = pre ++ [x] ++ mid ++ [x] ++ suf` via `List.nodup_iff_injective_get`
    rw [List.nodup_iff_injective_get] at hdup
    unfold Function.Injective at hdup
    push Not at hdup
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hdup
    wlog hlt_ij : i.val < j.val generalizing i j
    · exact this j i hij_eq.symm hij_ne.symm (by omega)
    let L' := L.take i.val ++ L.drop j.val
    have hL'_lt : L'.length < L.length := by
      simp only [L', List.length_append, List.length_take, List.length_drop]
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hhd' : L'.head? = some s := by
      by_cases hi0 : i.val = 0
      · simp only [L', hi0, List.take_zero, List.nil_append]
        have hdrop_hd : (L.drop j.val).head? = some (L.get j) := by
          cases hdj : L.drop j.val with
          | nil =>
            have := congrArg List.length hdj
            simp at this; have := j.isLt; omega
          | cons y ys =>
            simp only [List.head?_cons, Option.some.injEq]
            have h0 : (L.drop j.val)[0]'(by rw [hdj]; simp) = y := by simp [hdj]
            simp only [List.getElem_drop, add_zero] at h0
            exact h0.symm
        rw [hdrop_hd, ← hij_eq]
        have hget0 : L.get i = s := by
          cases L with
          | nil => exact absurd i.isLt (by simp)
          | cons a as =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            simp [hi0]
        rw [hget0]
      · have hne : L.take i.val ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; have := i.isLt; omega
        rw [List.head?_append_of_ne_nil _ hne]
        cases L with
        | nil => simp at hhd
        | cons a as =>
          cases hi_val : i.val with
          | zero => exact absurd hi_val hi0
          | succ m => simpa using hhd
    have hlt' : L'.getLast? = some t := by
      have hne : L.drop j.val ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; have := j.isLt; omega
      rw [List.getLast?_append_of_ne_nil _ hne]
      have hsub : L = L.take j.val ++ L.drop j.val := (List.take_append_drop j.val L).symm
      calc (L.drop j.val).getLast?
          = (L.take j.val ++ L.drop j.val).getLast? := (List.getLast?_append_of_ne_nil _ hne).symm
        _ = L.getLast? := by rw [← hsub]
        _ = some t := hlt
    have hPL' : ∀ x ∈ L', P x := by
      intro x hx
      rcases List.mem_append.1 hx with h1 | h2
      · exact hPL x (List.mem_of_mem_take h1)
      · exact hPL x (List.mem_of_mem_drop h2)
    have hch' : L'.IsChain (fun x y ↦ x = y ∨ R x y) := by
      rw [List.isChain_append]
      refine ⟨hch.take i.val, hch.drop j.val, fun x hx y hy ↦ ?_⟩
      -- `x` is the last element of `L.take i.val` (so `i.val > 0`, `x = L[i - 1]`)
      -- `y` is the first element of `L.drop j.val` (so `y = L[j] = L[i]`)
      have hi_pos : 0 < i.val := by
        cases hi_val : i.val with
        | zero => simp [hi_val] at hx
        | succ m => omega
      have hx_eq : x = L[i.val - 1]'(by have := i.isLt; omega) := by
        have hlen_t : (L.take i.val).length = i.val := List.length_take_of_le (le_of_lt i.isLt)
        have hlast : (L.take i.val).getLast? = some ((L.take i.val)[i.val - 1]'(by omega)) := by
          rw [List.getLast?_eq_getElem?]
          simp [hlen_t, show i.val - 1 < i.val by omega]
        rw [hlast] at hx
        have hget : (L.take i.val)[i.val - 1]'(by omega) =
            L[i.val - 1]'(by have := i.isLt; omega) :=
          List.getElem_take
        rw [hget] at hx
        exact (Option.some.inj hx).symm
      have hy_eq : y = L[i.val]'i.isLt := by
        have hhd_d : (L.drop j.val).head? = some (L[j.val]'j.isLt) := by
          cases hdj : L.drop j.val with
          | nil =>
            have := congrArg List.length hdj; simp at this; have := j.isLt; omega
          | cons z zs =>
            simp only [List.head?_cons, Option.some.injEq]
            have h0 : (L.drop j.val)[0]'(by rw [hdj]; simp) = z := by simp [hdj]
            simp only [List.getElem_drop, add_zero] at h0
            exact h0.symm
        rw [hhd_d] at hy
        have hyj : y = L.get j := (Option.some.inj hy).symm
        rw [hyj, ← hij_eq]
        rfl
      rw [hx_eq, hy_eq]
      have hadj := List.isChain_iff_getElem.1 hch (i.val - 1) (by have := i.isLt; omega)
      simpa [show i.val - 1 + 1 = i.val by omega] using hadj
    exact absurd (hmin L' hhd' hlt' hPL' hch') (not_le.2 hL'_lt)
  refine ⟨L, hnodup, hhd, hlt, hPL, ?_⟩
  rw [List.isChain_iff_getElem] at hch ⊢
  intro idx hidx
  have hne : L[idx]'(by omega) ≠ L[idx + 1]'hidx := by
    intro heq
    have hinj := List.nodup_iff_injective_get.1 hnodup
    have := hinj (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨idx + 1, hidx⟩) heq
    have := congrArg Fin.val this
    dsimp at this
    omega
  exact ⟨hne, (hch idx hidx).resolve_left hne⟩

/-- Convert `RectPath B s t` into a `Nodup` 4-neighbor walk `IsRectWalk B L s t`. -/
theorem rectPath_to_walk {h w : ℕ} {B : Fin h → Fin w → Prop} {s t : Fin h × Fin w}
    (hp : RectPath B s t) : ∃ L, IsRectWalk B L s t := by
  obtain ⟨L, hnd, hhd, hlt, hP, hch⟩ :=
    reflTransGen_to_nodup_walk (P := fun p ↦ ¬ B p.1 p.2) hp.1 (fun _ _ h ↦ h.2.1) hp.2
  exact ⟨L, hnd, hhd, hlt, hP, hch.imp fun _ _ h ↦ h.2.2.2⟩

/-- Horizontal displacement along any `IsKingWalk` is at most `L.length - 1`. -/
theorem isKingWalk_col_diff_le {h w : ℕ} {B : Fin h → Fin w → Prop}
    {L : List (Fin h × Fin w)} {s t : Fin h × Fin w} (hw : IsKingWalk B L s t) :
    (s.2.val : ℤ) - (t.2.val : ℤ) ≤ (L.length : ℤ) - 1 ∧
    (t.2.val : ℤ) - (s.2.val : ℤ) ≤ (L.length : ℤ) - 1 := by
  have hhd := hw.2.1
  have hlt := hw.2.2.1
  have hch := hw.2.2.2.2
  clear hw
  induction L generalizing s with
  | nil => simp at hhd
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt; simp
    | cons b tail =>
      have hab : KingAdj a b := (List.isChain_cons_cons.1 hch).1
      have hch' : (b :: tail).IsChain KingAdj := (List.isChain_cons_cons.1 hch).2
      have hlt' : (b :: tail).getLast? = some t := by simpa using hlt
      have ⟨h1, h2⟩ := ih rfl hlt' hch'
      have hba1 : (a.2.val : ℤ) - (b.2.val : ℤ) ≤ 1 := by have := hab.2.2.1; omega
      have hba2 : (b.2.val : ℤ) - (a.2.val : ℤ) ≤ 1 := by have := hab.2.2.2; omega
      simp only [List.length_cons] at h1 h2 ⊢
      omega

/-- Helper: in any finite loopless symmetric graph, any closed subset `C` of vertices (no edge
leaves `C`) has an even number of odd-degree vertices. -/
private theorem even_card_odd_deg_of_closed {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsymm : ∀ u v, adj u v → adj v u) (hirrefl : ∀ u, ¬ adj u u)
    (C : Finset V) (hclosed : ∀ u ∈ C, ∀ v, adj u v → v ∈ C) :
    Even (C.filter fun u ↦ Odd (Finset.univ.filter fun v ↦ adj u v).card).card := by
  classical
  -- Count directed edges `(u, v)` with `u ∈ C` and `adj u v`.
  let E : Finset (V × V) := (C ×ˢ C).filter fun e ↦ adj e.1 e.2
  have hE_even : Even E.card := by
    -- Pair `(u, v)` with `(v, u)` by strong induction on cardinality!
    have hgen : ∀ (n : ℕ) (S : Finset (V × V)), S.card = n →
        (∀ e ∈ S, (e.2, e.1) ∈ S ∧ e.1 ≠ e.2) → Even S.card := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro S hcard hS
        by_cases hemp : S = ∅
        · subst hemp; exact ⟨0, rfl⟩
        · obtain ⟨⟨a, b⟩, hab⟩ := Finset.nonempty_iff_ne_empty.2 hemp
          have hba : (b, a) ∈ S := (hS (a, b) hab).1
          have hne : a ≠ b := (hS (a, b) hab).2
          have hpair_ne : (a, b) ≠ (b, a) := fun h ↦ hne (congrArg Prod.fst h)
          let S' := (S.erase (a, b)).erase (b, a)
          have hcard' : S'.card + 2 = S.card := by
            have h1 : (b, a) ∈ S.erase (a, b) := Finset.mem_erase.2 ⟨hpair_ne.symm, hba⟩
            have h2 := Finset.card_erase_add_one h1
            have h3 := Finset.card_erase_add_one hab
            dsimp [S']; omega
          have hS' : ∀ e ∈ S', (e.2, e.1) ∈ S' ∧ e.1 ≠ e.2 := by
            intro e he
            simp only [S', Finset.mem_erase] at he ⊢
            refine ⟨⟨?_, ?_, (hS e he.2.2).1⟩, (hS e he.2.2).2⟩
            · intro h; apply he.2.1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            · intro h; apply he.1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          obtain ⟨m, hm⟩ := ih S'.card (by omega) S' rfl hS'
          exact ⟨m + 1, by omega⟩
    exact hgen E.card E rfl fun e he ↦ by
      simp only [E, Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨⟨⟨he.1.2, he.1.1⟩, hsymm _ _ he.2⟩, fun h ↦ hirrefl e.1 (h ▸ he.2)⟩
  -- `E.card = ∑ u ∈ C, deg u`
  have hsum_eq : E.card = ∑ u ∈ C, (Finset.univ.filter fun v ↦ adj u v).card := by
    have hpart : E.card = ∑ u ∈ C, (E.filter fun e ↦ e.1 = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, E, Finset.mem_product]
        constructor
        · intro h; exact ⟨a, h.1.1, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro u _ v _ huv
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact huv ((Finset.mem_filter.1 he1).2.symm.trans (Finset.mem_filter.1 he2).2)
    rw [hpart]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, E, Finset.mem_product, Finset.mem_univ, true_and] at hab ⊢
      exact hab.2 ▸ hab.1.2
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
      simp only [Finset.mem_filter] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hu, hclosed u hu v hv⟩, hv⟩, rfl⟩, rfl⟩
  rw [hsum_eq] at hE_even
  -- Parity of a sum equals parity of the number of odd summands!
  have hpar : ∀ s : Finset V, (Even (∑ u ∈ s, (Finset.univ.filter fun v ↦ adj u v).card)) ↔
      Even (s.filter fun u ↦ Odd (Finset.univ.filter fun v ↦ adj u v).card).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.filter_insert]
      by_cases hodd : Odd (Finset.univ.filter fun v ↦ adj a v).card
      · simp only [hodd, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h ↦ has (Finset.mem_filter.1 h).1)]
        rw [Nat.even_add, Nat.even_add_one, ← ih]
        have hnot : ¬ Even (Finset.univ.filter fun v ↦ adj a v).card := Nat.not_even_iff_odd.2 hodd
        simp [hnot]
      · simp only [hodd, ↓reduceIte]
        rw [Nat.even_add, ← ih]
        have hev : Even (Finset.univ.filter fun v ↦ adj a v).card := Nat.not_odd_iff_even.1 hodd
        simp [hev]
  exact (hpar C).1 hE_even

/-- **Finite-Rectangle Planar Duality Theorem**:
On a finite `h × w` grid (`h ≥ 1, w ≥ 1`) with blocked predicate `B`, EITHER:
1. There is a `Nodup` 4-neighbor unblocked walk `L` from some cell `(rL, 0)` in column `0` to some
   cell `(rR, w - 1)` in column `w - 1` avoiding `B`, OR
2. There is a `Nodup` 8-neighbor (king) blocked walk `K` inside `B` from some cell `(0, cT)` in
   row `0` to some cell `(h - 1, cB)` in row `h - 1`. -/
theorem rect_path_or_king_walk {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (B : Fin h → Fin w → Prop) :
    (∃ (rL rR : Fin h) (L : List (Fin h × Fin w)),
      IsRectWalk B L (rL, ⟨0, by omega⟩) (rR, ⟨w - 1, by omega⟩)) ∨
    (∃ (cT cB : Fin w) (K : List (Fin h × Fin w)),
      IsKingWalk B K (⟨0, by omega⟩, cT) (⟨h - 1, by omega⟩, cB)) := by
  classical
  by_cases hleft_right :
      ∃ rL rR : Fin h, RectPath B (rL, ⟨0, by omega⟩) (rR, ⟨w - 1, by omega⟩)
  · left
    obtain ⟨rL, rR, hp⟩ := hleft_right
    obtain ⟨L, hL⟩ := rectPath_to_walk hp
    exact ⟨rL, rR, L, hL⟩
  · right
    push Not at hleft_right
    -- `inR r c` means cell `(r, c)` is reachable via `RectPath B` from column `0`.
    let inR : Fin h → Fin w → Bool := fun r c ↦
      decide (∃ rL : Fin h, RectPath B (rL, ⟨0, by omega⟩) (r, c))
    -- Key closure properties of `inR`:
    have hinR_col0 : ∀ r : Fin h, ¬ B r ⟨0, by omega⟩ → inR r ⟨0, by omega⟩ = true := by
      intro r hnb
      simp only [inR, decide_eq_true_eq]
      exact ⟨r, hnb, Relation.ReflTransGen.refl⟩
    have hinR_colLast : ∀ r : Fin h, inR r ⟨w - 1, by omega⟩ = false := by
      intro r
      simp only [inR, decide_eq_false_iff_not]
      intro ⟨rL, hp⟩
      exact hleft_right rL r hp
    have hinR_notB : ∀ r c, inR r c = true → ¬ B r c := by
      intro r c h
      simp only [inR, decide_eq_true_eq] at h
      obtain ⟨rL, hnb, hreach⟩ := h
      cases hreach with
      | refl => exact hnb
      | tail _ hstep => exact hstep.2.1
    have hinR_adj : ∀ p q : Fin h × Fin w, RectAdj p q → inR p.1 p.2 = true →
        ¬ B q.1 q.2 → inR q.1 q.2 = true := by
      intro p q hadj hp hnbq
      have hnbp : ¬ B p.1 p.2 := hinR_notB p.1 p.2 hp
      simp only [inR, decide_eq_true_eq] at hp ⊢
      obtain ⟨rL, hnbL, hreach⟩ := hp
      exact ⟨rL, hnbL, hreach.tail ⟨hnbp, hnbq, hadj⟩⟩
    -- Extended cell indicator `extR (y : Fin h) (x : ℤ) : Bool`:
    -- `x < 0` → `true`, `x ≥ w` → `false`, `0 ≤ x < w` → `inR y x`.
    let extR : Fin h → ℤ → Bool := fun y x ↦
      if hx0 : x < 0 then true
      else if hxw : x < (w : ℤ) then inR y ⟨x.toNat, by omega⟩
      else false
    -- Dual corner graph on `D := Fin (h + 1) × Fin (w + 1)`:
    -- Vertical boundary edge between `(y, x)` and `(y + 1, x)` (`0 ≤ y < h, 0 ≤ x ≤ w`)
    -- iff `extR y (x - 1) ≠ extR y x`.
    -- Horizontal boundary edge between `(y, x)` and `(y, x + 1)` (`0 < y < h, 0 ≤ x < w`)
    -- iff `extR (y - 1) x ≠ extR y x`.
    let vDual (y : Fin h) (x : Fin (w + 1)) : Bool :=
      xor (extR y ((x.val : ℤ) - 1)) (extR y (x.val : ℤ))
    let hDual (y : ℕ) (hy0 : 0 < y) (hyh : y < h) (x : Fin w) : Bool :=
      xor (extR ⟨y - 1, by omega⟩ (x.val : ℤ)) (extR ⟨y, hyh⟩ (x.val : ℤ))
    let dualAdj : (Fin (h + 1) × Fin (w + 1)) → (Fin (h + 1) × Fin (w + 1)) → Prop := fun p q ↦
      (p.2 = q.2 ∧
        ((∃ hy : p.1.val < h, q.1.val = p.1.val + 1 ∧ vDual ⟨p.1.val, hy⟩ p.2 = true) ∨
         (∃ hy : q.1.val < h, p.1.val = q.1.val + 1 ∧ vDual ⟨q.1.val, hy⟩ p.2 = true))) ∨
      (p.1 = q.1 ∧ ∃ (hy0 : 0 < p.1.val) (hyh : p.1.val < h),
        ((∃ hx : p.2.val < w, q.2.val = p.2.val + 1 ∧ hDual p.1.val hy0 hyh ⟨p.2.val, hx⟩ = true) ∨
         (∃ hx : q.2.val < w, p.2.val = q.2.val + 1 ∧ hDual p.1.val hy0 hyh ⟨q.2.val, hx⟩ = true)))
    have hdual_symm : ∀ p q, dualAdj p q → dualAdj q p := by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      rcases hpq with ⟨hx, ⟨hy, h1, h2⟩ | ⟨hy, h1, h2⟩⟩ |
        ⟨hy, hy0, hyh, ⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩⟩
      · left; exact ⟨hx.symm, Or.inr ⟨hy, h1, hx ▸ h2⟩⟩
      · left; exact ⟨hx.symm, Or.inl ⟨hy, h1, hx ▸ h2⟩⟩
      · dsimp at hy; subst hy; right; exact ⟨rfl, hy0, hyh, Or.inr ⟨hx, h1, h2⟩⟩
      · dsimp at hy; subst hy; right; exact ⟨rfl, hy0, hyh, Or.inl ⟨hx, h1, h2⟩⟩
    have hdual_irrefl : ∀ p, ¬ dualAdj p p := by
      intro p h
      rcases h with ⟨_, ⟨_, h1, _⟩ | ⟨_, h1, _⟩⟩ | ⟨_, _, _, ⟨_, h1, _⟩ | ⟨_, h1, _⟩⟩ <;> omega
    -- Even degree at every interior row `0 < p.1.val < h`!
    have hdeg_even_mid : ∀ p : Fin (h + 1) × Fin (w + 1), 0 < p.1.val → p.1.val < h →
        Even (Finset.univ.filter fun q ↦ dualAdj p q).card := by
      intro p hy0 hyh
      let y := p.1.val
      let x := p.2.val
      -- Exact 4 possible incident neighbors (up, down, optional left, optional right)
      let pU : Fin (h + 1) × Fin (w + 1) := (⟨y - 1, by omega⟩, p.2)
      let pD : Fin (h + 1) × Fin (w + 1) := (⟨y + 1, by omega⟩, p.2)
      let a := extR ⟨y - 1, by omega⟩ ((x : ℤ) - 1)
      let b := extR ⟨y - 1, by omega⟩ (x : ℤ)
      let c := extR ⟨y, hyh⟩ ((x : ℤ) - 1)
      let d := extR ⟨y, hyh⟩ (x : ℤ)
      have hU_iff : dualAdj p pU ↔ xor a b = true := by
        simp only [dualAdj, pU, a, b, vDual]
        constructor
        · rintro (⟨_, ⟨_, h1, _⟩ | ⟨hy', _, hv⟩⟩ | ⟨h1, _⟩)
          · omega
          · exact hv
          · have := congrArg Fin.val h1; dsimp at this; omega
        · intro hv
          left; exact ⟨trivial, Or.inr ⟨by omega, by omega, hv⟩⟩
      have hD_iff : dualAdj p pD ↔ xor c d = true := by
        simp only [dualAdj, pD, c, d, vDual]
        constructor
        · rintro (⟨_, ⟨hy', _, hv⟩ | ⟨_, h1, _⟩⟩ | ⟨h1, _⟩)
          · exact hv
          · omega
          · have := congrArg Fin.val h1; dsimp at this; omega
        · intro hv
          left; exact ⟨trivial, Or.inl ⟨hyh, rfl, hv⟩⟩
      have hL_zero : x = 0 → xor a c = false := by
        intro hx0; simp [a, c, extR, hx0]
      have hR_last : x = w → xor b d = false := by
        intro hxw; simp [b, d, extR, hxw]
      -- Compute exact cardinality from the boolean tuple `(xor a b, xor c d, xor a c, xor b d)`!
      let bU := xor a b
      let bD := xor c d
      let bL := xor a c
      let bR := xor b d
      have hcard_eq : (Finset.univ.filter fun q ↦ dualAdj p q).card =
          (if bU then 1 else 0) + (if bD then 1 else 0) +
          (if bL then 1 else 0) + (if bR then 1 else 0) := by
        let S := Finset.univ.filter fun q ↦ dualAdj p q
        let SU := S.filter fun q ↦ q.1.val + 1 = y
        let SD := S.filter fun q ↦ q.1.val = y + 1
        let SL := S.filter fun q ↦ q.1 = p.1 ∧ q.2.val + 1 = x
        let SR := S.filter fun q ↦ q.1 = p.1 ∧ q.2.val = x + 1
        have hS_eq : S = SU ∪ SD ∪ SL ∪ SR := by
          ext q
          simp only [Finset.mem_union, SU, SD, SL, SR, Finset.mem_filter]
          constructor
          · intro hq
            have hadj := (Finset.mem_filter.1 hq).2
            rcases hadj with ⟨_, ⟨_, h1, _⟩ | ⟨_, h1, _⟩⟩ | ⟨h1, _, _, ⟨_, h2, _⟩ | ⟨_, h2, _⟩⟩
            · left; left; right; exact ⟨hq, h1⟩
            · left; left; left; exact ⟨hq, by omega⟩
            · right; exact ⟨hq, h1.symm, h2⟩
            · left; right; exact ⟨hq, h1.symm, by omega⟩
          · rintro (((h | h) | h) | h) <;> exact h.1
        have hdisj1 : Disjoint SU SD := by
          rw [Finset.disjoint_left]; intro q h1 h2
          simp only [SU, SD, Finset.mem_filter] at h1 h2; omega
        have hdisj2 : Disjoint (SU ∪ SD) SL := by
          rw [Finset.disjoint_left]; intro q h1 h2
          simp only [Finset.mem_union, SU, SD, SL, Finset.mem_filter] at h1 h2
          have := congrArg Fin.val h2.2.1; rcases h1 with h1 | h1 <;> omega
        have hdisj3 : Disjoint (SU ∪ SD ∪ SL) SR := by
          rw [Finset.disjoint_left]; intro q h1 h2
          simp only [Finset.mem_union, SU, SD, SL, SR, Finset.mem_filter] at h1 h2
          have := congrArg Fin.val h2.2.1
          rcases h1 with (h1 | h1) | h1 <;> omega
        change S.card = _
        rw [hS_eq, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
          Finset.card_union_of_disjoint hdisj1]
        have hcU : SU.card = if bU then 1 else 0 := by
          have hsub : SU = if bU then {pU} else ∅ := by
            ext q; split_ifs with h
            · simp only [SU, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hadj, hq1⟩
                rcases hadj with ⟨hx, _⟩ | ⟨h1, _⟩
                · exact Prod.ext (Fin.ext (by dsimp [pU]; omega)) hx.symm
                · have := congrArg Fin.val h1; omega
              · rintro rfl; exact ⟨hU_iff.2 h, by dsimp [pU]; omega⟩
            · simp only [SU, S, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_and]
              intro hadj hq1
              have hqp : q = pU := by
                rcases hadj with ⟨hx, _⟩ | ⟨h1, _⟩
                · exact Prod.ext (Fin.ext (by dsimp [pU]; omega)) hx.symm
                · have := congrArg Fin.val h1; omega
              exact h (hU_iff.1 (hqp ▸ hadj))
          rw [hsub]; split_ifs <;> simp
        have hcD : SD.card = if bD then 1 else 0 := by
          have hsub : SD = if bD then {pD} else ∅ := by
            ext q; split_ifs with h
            · simp only [SD, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hadj, hq1⟩
                rcases hadj with ⟨hx, _⟩ | ⟨h1, _⟩
                · exact Prod.ext (Fin.ext (by dsimp [pD]; omega)) hx.symm
                · have := congrArg Fin.val h1; omega
              · rintro rfl; exact ⟨hD_iff.2 h, by dsimp [pD]⟩
            · simp only [SD, S, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_and]
              intro hadj hq1
              have hqp : q = pD := by
                rcases hadj with ⟨hx, _⟩ | ⟨h1, _⟩
                · exact Prod.ext (Fin.ext (by dsimp [pD]; omega)) hx.symm
                · have := congrArg Fin.val h1; omega
              exact h (hD_iff.1 (hqp ▸ hadj))
          rw [hsub]; split_ifs <;> simp
        have hcL : SL.card = if bL then 1 else 0 := by
          by_cases hx0 : x = 0
          · have hbL : bL = false := hL_zero hx0
            have hSL : SL = ∅ := by
              ext q; simp only [SL, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
            rw [hSL, hbL]; simp
          · let pL : Fin (h + 1) × Fin (w + 1) := (p.1, ⟨x - 1, by omega⟩)
            have hL_iff : dualAdj p pL ↔ bL = true := by
              simp only [dualAdj, pL, bL, a, c, hDual]
              constructor
              · rintro (⟨hx, _⟩ | ⟨_, _, _, ⟨_, h1, _⟩ | ⟨hx', _, hh⟩⟩)
                · have := congrArg Fin.val hx; dsimp at this; omega
                · omega
                · have hcast : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
                  rwa [hcast] at hh
              · intro hh
                right; refine ⟨trivial, hy0, hyh, Or.inr ⟨by omega, by omega, ?_⟩⟩
                have hcast : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
                rwa [hcast]
            have hsub : SL = if bL then {pL} else ∅ := by
              ext q; split_ifs with h
              · simp only [SL, S, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                constructor
                · rintro ⟨_, hq1, hq2⟩
                  exact Prod.ext hq1 (Fin.ext (by dsimp [pL]; omega))
                · rintro rfl; exact ⟨hL_iff.2 h, rfl, by dsimp [pL]; omega⟩
              · simp only [SL, S, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false, not_and]
                intro hadj hq1 hq2
                have hqp : q = pL := Prod.ext hq1 (Fin.ext (by dsimp [pL]; omega))
                exact h (hL_iff.1 (hqp ▸ hadj))
            rw [hsub]; split_ifs <;> simp
        have hcR : SR.card = if bR then 1 else 0 := by
          by_cases hxw : x = w
          · have hbR : bR = false := hR_last hxw
            have hSR : SR = ∅ := by
              ext q; simp only [SR, Finset.mem_filter, Finset.notMem_empty, iff_false]
              intro ⟨_, _, hq2⟩; have := q.2.isLt; omega
            rw [hSR, hbR]; simp
          · let pR : Fin (h + 1) × Fin (w + 1) := (p.1, ⟨x + 1, by omega⟩)
            have hR_iff : dualAdj p pR ↔ bR = true := by
              simp only [dualAdj, pR, bR, b, d, hDual]
              constructor
              · rintro (⟨hx, _⟩ | ⟨_, _, _, ⟨hx', _, hh⟩ | ⟨_, h1, _⟩⟩)
                · have := congrArg Fin.val hx; dsimp at this; omega
                · exact hh
                · omega
              · intro hh
                right; exact ⟨trivial, hy0, hyh, Or.inl ⟨by omega, rfl, hh⟩⟩
            have hsub : SR = if bR then {pR} else ∅ := by
              ext q; split_ifs with h
              · simp only [SR, S, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                constructor
                · rintro ⟨_, hq1, hq2⟩
                  exact Prod.ext hq1 (Fin.ext (by dsimp [pR]; omega))
                · rintro rfl; exact ⟨hR_iff.2 h, rfl, by dsimp [pR]⟩
              · simp only [SR, S, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false, not_and]
                intro hadj hq1 hq2
                have hqp : q = pR := Prod.ext hq1 (Fin.ext (by dsimp [pR]; omega))
                exact h (hR_iff.1 (hqp ▸ hadj))
            rw [hsub]; split_ifs <;> simp
        rw [hcU, hcD, hcL, hcR]
      rw [hcard_eq]
      dsimp only [bU, bD, bL, bR]
      have hev : ∀ u v r s : Bool,
          Even ((((if (u ^^ v) = true then 1 else 0) + (if (r ^^ s) = true then 1 else 0)) +
            (if (u ^^ r) = true then 1 else 0)) + (if (v ^^ s) = true then 1 else 0)) := by
        decide
      exact hev a b c d
    -- Degree on the top row `y = 0`: `1` iff `vDual ⟨0, _⟩ x = true`, else `0`!
    have hdeg_top : ∀ x : Fin (w + 1),
        (Finset.univ.filter fun q ↦ dualAdj (⟨0, by omega⟩, x) q).card =
          if vDual ⟨0, by omega⟩ x then 1 else 0 := by
      intro x
      let pD : Fin (h + 1) × Fin (w + 1) := (⟨1, by omega⟩, x)
      have hsub : (Finset.univ.filter fun q ↦ dualAdj (⟨0, by omega⟩, x) q) =
          if vDual ⟨0, by omega⟩ x then {pD} else ∅ := by
        ext q; split_ifs with hv
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hadj
            rcases hadj with ⟨hx, ⟨_, h1, _⟩ | ⟨_, h1, _⟩⟩ | ⟨_, hy0, _⟩
            · exact Prod.ext (Fin.ext h1) hx.symm
            · dsimp at h1; omega
            · dsimp at hy0; omega
          · rintro rfl
            left; exact ⟨rfl, Or.inl ⟨by dsimp; omega, rfl, hv⟩⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hadj
          rcases hadj with ⟨_, ⟨_, _, h2⟩ | ⟨_, h1, _⟩⟩ | ⟨_, hy0, _⟩
          · exact hv h2
          · dsimp at h1; omega
          · dsimp at hy0; omega
      rw [hsub]; split_ifs <;> simp
    -- Odd number of `x : Fin (w + 1)` have `vDual ⟨0, _⟩ x = true` (telescoping XOR!).
    have htop_odd : Odd (Finset.univ.filter fun x : Fin (w + 1) ↦ vDual ⟨0, by omega⟩ x =
      true).card := by
      have htele : ∀ n : ℕ, n ≤ w →
          ((Finset.range (n + 1)).filter fun j : ℕ ↦
            xor (extR ⟨0, by omega⟩ ((j : ℤ) - 1)) (extR ⟨0, by omega⟩ (j : ℤ)) = true).card % 2 =
          if xor (extR ⟨0, by omega⟩ (-1)) (extR ⟨0, by omega⟩ (n : ℤ)) then 1 else 0 := by
        intro n
        induction n with
        | zero =>
          intro _
          simp only [Nat.zero_add, Finset.range_one, Finset.filter_singleton, Int.natCast_zero,
            zero_sub]
          split_ifs <;> simp
        | succ n ih =>
          intro hnw
          rw [Finset.range_add_one, Finset.filter_insert]
          have hnot : n + 1 ∉ Finset.range (n + 1) := by simp
          have ih' := ih (by omega)
          have hcast : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
          have hstep_mod : ∀ (m : ℕ) (a b c : Bool),
              m % 2 = (if xor a b then 1 else 0) →
              (if xor b c = true then m + 1 else m) % 2 = if xor a c then 1 else 0 := by
            intro m a b c hm
            cases a <;> cases b <;> cases c <;> simp at hm ⊢ <;> omega
          have hcard_ins :
              (if (extR ⟨0, by omega⟩ (((n + 1 : ℕ) : ℤ) - 1) ^^
                  extR ⟨0, by omega⟩ ((n + 1 : ℕ) : ℤ)) = true
                then insert (n + 1) ((Finset.range (n + 1)).filter fun j : ℕ ↦
                  (extR ⟨0, by omega⟩ ((j : ℤ) - 1) ^^ extR ⟨0, by omega⟩ (j : ℤ)) = true)
                else (Finset.range (n + 1)).filter fun j : ℕ ↦
                  (extR ⟨0, by omega⟩ ((j : ℤ) - 1) ^^ extR ⟨0, by omega⟩ (j : ℤ)) = true).card =
              if (extR ⟨0, by omega⟩ (n : ℤ) ^^ extR ⟨0, by omega⟩ ((n + 1 : ℕ) : ℤ)) = true
              then ((Finset.range (n + 1)).filter fun j : ℕ ↦
                (extR ⟨0, by omega⟩ ((j : ℤ) - 1) ^^ extR ⟨0, by omega⟩ (j : ℤ)) = true).card + 1
              else ((Finset.range (n + 1)).filter fun j : ℕ ↦
                (extR ⟨0, by omega⟩ ((j : ℤ) - 1) ^^ extR ⟨0, by omega⟩ (j : ℤ)) = true).card := by
            rw [hcast]
            split_ifs
            · exact Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_filter.1 h).1)
            · rfl
          rw [hcard_ins]
          exact hstep_mod _ _ _ _ ih'
      have hcard_eq : (Finset.univ.filter fun x : Fin (w + 1) ↦ vDual ⟨0, by omega⟩ x = true).card =
          ((Finset.range (w + 1)).filter fun j : ℕ ↦
            xor (extR ⟨0, by omega⟩ ((j : ℤ) - 1)) (extR ⟨0, by omega⟩ (j : ℤ)) = true).card := by
        refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, vDual] at hx ⊢
          exact ⟨x.isLt, hx⟩
        · intro x _ y _ h; exact Fin.ext h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨⟨j, hj.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
      rw [hcard_eq, Nat.odd_iff, htele w le_rfl]
      have hL : extR ⟨0, by omega⟩ (-1) = true := by simp [extR]
      have hR : extR ⟨0, by omega⟩ (w : ℤ) = false := by simp [extR]
      rw [hL, hR]; decide
    -- Reachable set `C` from the top row `y = 0` in `dualAdj`: MUST hit the bottom row `y = h`!
    let C : Finset (Fin (h + 1) × Fin (w + 1)) :=
      Finset.univ.filter fun p ↦ ∃ x₀ : Fin (w + 1),
        Relation.ReflTransGen dualAdj (⟨0, by omega⟩, x₀) p
    have hhit_bot : ∃ x₀ xh : Fin (w + 1),
        Relation.ReflTransGen dualAdj (⟨0, by omega⟩, x₀) (⟨h, by omega⟩, xh) := by
      by_contra hno
      push Not at hno
      have hclosed : ∀ u ∈ C, ∀ v, dualAdj u v → v ∈ C := by
        intro u hu v huv
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨x₀, hx₀⟩ := hu
        exact ⟨x₀, hx₀.tail huv⟩
      have hev := even_card_odd_deg_of_closed dualAdj hdual_symm hdual_irrefl C hclosed
      -- The odd-degree vertices of `C` are EXACTLY `{(0, x) : vDual 0 x = true}`!
      have hodd_eq : (C.filter fun u ↦ Odd (Finset.univ.filter fun v ↦ dualAdj u v).card).card =
          (Finset.univ.filter fun x : Fin (w + 1) ↦ vDual ⟨0, by omega⟩ x = true).card := by
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, C, Finset.mem_univ, true_and] at hp ⊢
          have hy0 : p.1.val = 0 := by
            by_contra hne
            by_cases hlt : p.1.val < h
            · exact (Nat.not_even_iff_odd.2 hp.2) (hdeg_even_mid p (by omega) hlt)
            · have hph : p.1 = ⟨h, by omega⟩ := Fin.ext (by dsimp; have := p.1.isLt; omega)
              obtain ⟨x₀, hx₀⟩ := hp.1
              exact hno x₀ p.2 (hph ▸ hx₀)
          have hp0 : p = (⟨0, by omega⟩, p.2) := Prod.ext (Fin.ext hy0) rfl
          rw [hp0, hdeg_top] at hp
          cases hv : vDual ⟨0, by omega⟩ p.2
          · simp [hv] at hp
          · rfl
        · intro p₁ hp₁ p₂ hp₂ hx
          simp only [Finset.mem_filter, C, Finset.mem_univ, true_and] at hp₁ hp₂
          have h1 : p₁.1.val = 0 := by
            by_contra hne
            by_cases hlt : p₁.1.val < h
            · exact (Nat.not_even_iff_odd.2 hp₁.2) (hdeg_even_mid p₁ (by omega) hlt)
            · have hph : p₁.1 = ⟨h, by omega⟩ := Fin.ext (by dsimp; have := p₁.1.isLt; omega)
              obtain ⟨x₀, hx₀⟩ := hp₁.1; exact hno x₀ p₁.2 (hph ▸ hx₀)
          have h2 : p₂.1.val = 0 := by
            by_contra hne
            by_cases hlt : p₂.1.val < h
            · exact (Nat.not_even_iff_odd.2 hp₂.2) (hdeg_even_mid p₂ (by omega) hlt)
            · have hph : p₂.1 = ⟨h, by omega⟩ := Fin.ext (by dsimp; have := p₂.1.isLt; omega)
              obtain ⟨x₀, hx₀⟩ := hp₂.1; exact hno x₀ p₂.2 (hph ▸ hx₀)
          exact Prod.ext (Fin.ext (h1.trans h2.symm)) hx
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨(⟨0, by omega⟩, x), ?_, rfl⟩
          simp only [Finset.mem_filter, C, Finset.mem_univ, true_and]
          refine ⟨⟨x, Relation.ReflTransGen.refl⟩, ?_⟩
          rw [hdeg_top, hx]; decide
      rw [hodd_eq] at hev
      exact (Nat.not_even_iff_odd.2 htop_odd) hev
    -- Extract a `Nodup` dual walk from `(0, x₀)` to `(h, xh)` and lift its `¬R`-side cells!
    obtain ⟨x₀, xh, hreach_dual⟩ := hhit_bot
    have hstep_cell : ∀ p q : Fin (h + 1) × Fin (w + 1), dualAdj p q →
        ∃ z : Fin h × Fin w, B z.1 z.2 ∧
          (z.1.val = p.1.val ∨ z.1.val + 1 = p.1.val) ∧
          (z.2.val = p.2.val ∨ z.2.val + 1 = p.2.val) ∧
          (z.1.val = q.1.val ∨ z.1.val + 1 = q.1.val) ∧
          (z.2.val = q.2.val ∨ z.2.val + 1 = q.2.val) := by
      intro p q hpq
      have hv_cell : ∀ (y : Fin h) (x : Fin (w + 1)), vDual y x = true →
          ∃ c : Fin w, B y c ∧ (c.val = x.val ∨ c.val + 1 = x.val) := by
        intro y x hv
        simp only [vDual] at hv
        by_cases hx0 : x.val = 0
        · have hL : extR y ((x.val : ℤ) - 1) = true := by simp [extR, hx0]
          have hR : extR y (x.val : ℤ) = inR y ⟨0, by omega⟩ := by
            simp only [extR, hx0, Int.natCast_zero, lt_self_iff_false, ↓reduceDIte,
              show (0 : ℤ) < (w : ℤ) by omega]; rfl
          rw [hL, hR] at hv
          have hf : inR y ⟨0, by omega⟩ = false := by cases h : inR y ⟨0, by omega⟩ <;> simp_all
          have hB : B y ⟨0, by omega⟩ := by
            by_contra hnb; rw [hinR_col0 y hnb] at hf; exact Bool.false_ne_true hf.symm
          exact ⟨⟨0, by omega⟩, hB, Or.inl (by dsimp; omega)⟩
        · by_cases hxw : x.val = w
          · have hR : extR y (x.val : ℤ) = false := by simp [extR, hxw]
            have hL : extR y ((x.val : ℤ) - 1) = inR y ⟨w - 1, by omega⟩ := by
              have h1 : ¬ ((x.val : ℤ) - 1 < 0) := by omega
              have h2 : (x.val : ℤ) - 1 < (w : ℤ) := by omega
              simp only [extR, h1, h2, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [hL, hR, hinR_colLast y] at hv
            simp at hv
          · have hL : extR y ((x.val : ℤ) - 1) = inR y ⟨x.val - 1, by omega⟩ := by
              have h1 : ¬ ((x.val : ℤ) - 1 < 0) := by omega
              have h2 : (x.val : ℤ) - 1 < (w : ℤ) := by omega
              simp only [extR, h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
            have hR : extR y (x.val : ℤ) = inR y ⟨x.val, by omega⟩ := by
              have h1 : ¬ ((x.val : ℤ) < 0) := by omega
              have h2 : (x.val : ℤ) < (w : ℤ) := by omega
              simp only [extR, h1, h2, ↓reduceDIte]; rfl
            rw [hL, hR] at hv
            cases h1 : inR y ⟨x.val - 1, by omega⟩ <;> cases h2 : inR y ⟨x.val, by omega⟩
            · simp [h1, h2] at hv
            · refine ⟨⟨x.val - 1, by omega⟩, ?_, Or.inr (by dsimp; omega)⟩
              by_contra hnb
              have := hinR_adj (y, ⟨x.val, by omega⟩) (y, ⟨x.val - 1, by omega⟩)
                (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩) h2 hnb
              rw [h1] at this; exact Bool.false_ne_true this
            · refine ⟨⟨x.val, by omega⟩, ?_, Or.inl rfl⟩
              by_contra hnb
              have := hinR_adj (y, ⟨x.val - 1, by omega⟩) (y, ⟨x.val, by omega⟩)
                (Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩) h1 hnb
              rw [h2] at this; exact Bool.false_ne_true this
            · simp [h1, h2] at hv
      have hh_cell : ∀ (y : ℕ) (hy0 : 0 < y) (hyh : y < h) (x : Fin w),
          hDual y hy0 hyh x = true →
          ∃ r : Fin h, B r x ∧ (r.val = y ∨ r.val + 1 = y) := by
        intro y hy0 hyh x hh'
        simp only [hDual] at hh'
        have h1 : extR ⟨y - 1, by omega⟩ (x.val : ℤ) = inR ⟨y - 1, by omega⟩ x := by
          have ha : ¬ ((x.val : ℤ) < 0) := by omega
          have hb : (x.val : ℤ) < (w : ℤ) := by have := x.isLt; omega
          simp only [extR, ha, hb, ↓reduceDIte]; rfl
        have h2 : extR ⟨y, hyh⟩ (x.val : ℤ) = inR ⟨y, hyh⟩ x := by
          have ha : ¬ ((x.val : ℤ) < 0) := by omega
          have hb : (x.val : ℤ) < (w : ℤ) := by have := x.isLt; omega
          simp only [extR, ha, hb, ↓reduceDIte]; rfl
        rw [h1, h2] at hh'
        cases hc1 : inR ⟨y - 1, by omega⟩ x <;> cases hc2 : inR ⟨y, hyh⟩ x
        · simp [hc1, hc2] at hh'
        · refine ⟨⟨y - 1, by omega⟩, ?_, Or.inr (by dsimp; omega)⟩
          by_contra hnb
          have := hinR_adj (⟨y, hyh⟩, x) (⟨y - 1, by omega⟩, x)
            (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩) hc2 hnb
          rw [hc1] at this; exact Bool.false_ne_true this
        · refine ⟨⟨y, hyh⟩, ?_, Or.inl rfl⟩
          by_contra hnb
          have := hinR_adj (⟨y - 1, by omega⟩, x) (⟨y, hyh⟩, x)
            (Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩) hc1 hnb
          rw [hc2] at this; exact Bool.false_ne_true this
        · simp [hc1, hc2] at hh'
      rcases hpq with ⟨hx, ⟨hy, hq1, hv⟩ | ⟨hy, hp1, hv⟩⟩ |
          ⟨hy, hy0, hyh, ⟨hx, hq2, hh'⟩ | ⟨hx, hp2, hh'⟩⟩
      · obtain ⟨c, hB, hc⟩ := hv_cell ⟨p.1.val, hy⟩ p.2 hv
        exact ⟨(⟨p.1.val, hy⟩, c), hB, Or.inl rfl, hc, Or.inr (by dsimp; omega), hx ▸ hc⟩
      · obtain ⟨c, hB, hc⟩ := hv_cell ⟨q.1.val, hy⟩ p.2 hv
        exact ⟨(⟨q.1.val, hy⟩, c), hB, Or.inr (by dsimp; omega), hc, Or.inl rfl, hx ▸ hc⟩
      · obtain ⟨r, hB, hr⟩ := hh_cell p.1.val hy0 hyh ⟨p.2.val, hx⟩ hh'
        exact ⟨(r, ⟨p.2.val, hx⟩), hB, hr, Or.inl rfl, by rw [← hy]; exact hr,
          Or.inr (by dsimp; omega)⟩
      · obtain ⟨r, hB, hr⟩ := hh_cell p.1.val hy0 hyh ⟨q.2.val, hx⟩ hh'
        exact ⟨(r, ⟨q.2.val, hx⟩), hB, hr, Or.inr (by dsimp; omega), by rw [← hy]; exact hr,
          Or.inl rfl⟩
    let KStep : (Fin h × Fin w) → (Fin h × Fin w) → Prop :=
      fun z₁ z₂ ↦ B z₁.1 z₁.2 ∧ B z₂.1 z₂.2 ∧ KingAdj z₁ z₂
    have hnear_king : ∀ (p : Fin (h + 1) × Fin (w + 1)) (z₁ z₂ : Fin h × Fin w),
        B z₁.1 z₁.2 → B z₂.1 z₂.2 →
        (z₁.1.val = p.1.val ∨ z₁.1.val + 1 = p.1.val) →
        (z₁.2.val = p.2.val ∨ z₁.2.val + 1 = p.2.val) →
        (z₂.1.val = p.1.val ∨ z₂.1.val + 1 = p.1.val) →
        (z₂.2.val = p.2.val ∨ z₂.2.val + 1 = p.2.val) →
        Relation.ReflTransGen KStep z₁ z₂ := by
      intro p z₁ z₂ hB1 hB2 hr1 hc1 hr2 hc2
      by_cases heq : z₁ = z₂
      · subst heq; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨hB1, hB2, heq, ⟨by omega, by omega⟩, ⟨by omega,
        by omega⟩⟩
    have hlift : ∀ q : Fin (h + 1) × Fin (w + 1),
        Relation.ReflTransGen dualAdj (⟨0, by omega⟩, x₀) q →
        q.1.val > 0 →
        ∃ (cT : Fin w) (z : Fin h × Fin w),
          B ⟨0, by omega⟩ cT ∧ B z.1 z.2 ∧
          (z.1.val = q.1.val ∨ z.1.val + 1 = q.1.val) ∧
          (z.2.val = q.2.val ∨ z.2.val + 1 = q.2.val) ∧
          Relation.ReflTransGen KStep (⟨0, by omega⟩, cT) z := by
      intro q hreach
      induction hreach with
      | refl => intro h0; dsimp at h0; omega
      | @tail p q _ hpq ih =>
        intro hq_pos
        obtain ⟨z, hBz, hp1, hp2, hq1, hq2⟩ := hstep_cell p q hpq
        by_cases hp0 : p.1.val = 0
        · have hz0 : z.1 = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          refine ⟨z.2, z, hz0 ▸ hBz, hBz, hq1, hq2, ?_⟩
          have hpair : (⟨0, by omega⟩, z.2) = z := Prod.ext hz0.symm rfl
          rw [hpair]
        · obtain ⟨cT, z', hB0, hBz', hp1', hp2', hkpath⟩ := ih (by omega)
          exact ⟨cT, z, hB0, hBz, hq1, hq2,
            hkpath.trans (hnear_king p z' z hBz' hBz hp1' hp2' hp1 hp2)⟩
    obtain ⟨cT, z, hB0, hBz, hzh, _, hkpath⟩ :=
      hlift (⟨h, by omega⟩, xh) hreach_dual (by dsimp; omega)
    have hzr : z.1 = ⟨h - 1, by omega⟩ := Fin.ext (by dsimp at hzh ⊢; have := z.1.isLt; omega)
    have hzeq : z = (⟨h - 1, by omega⟩, z.2) := Prod.ext hzr rfl
    rw [hzeq] at hkpath
    obtain ⟨K, hnd, hhd, hlt, hBK, hch⟩ :=
      reflTransGen_to_nodup_walk (P := fun p ↦ B p.1 p.2) hB0 (fun _ _ h ↦ h.2.1) hkpath
    exact ⟨cT, z.2, K, hnd, hhd, hlt, hBK, hch.imp fun _ _ h ↦ h.2.2.2⟩

end RectangleDuality

end Papers.arxiv_2407_17947

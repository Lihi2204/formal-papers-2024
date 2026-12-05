module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2404_17502.AnchoredIPM
public import Papers.arxiv_2404_17502.PartitionSet
public import Papers.arxiv_2404_17502.Strings
public import Papers.arxiv_2404_17502.TauRuns

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended Internal Pattern Matching — Periodic Runs, Anchors & Query Algorithm

Supporting infrastructure for **Theorem 3.7** from Section 3 (lines
379–443) of Gabriel Bathie, Panagiotis Charalampopoulos, and Tatiana Starikovskaya, *Internal
Pattern Matching in Small Space and Applications* (`arXiv:2404.17502`, CPM 2024):

* **Unique containing `τ`-run & Lyndon root primitivity**: `exists_unique_tauRun_containing`,
  `lyndonRoot_primitive`, `lyndonRoot_occurs_iff_mod`, `same_lyndonRoot_of_common_long`.
* **Step 1 (4-case periodic decision + witness)**: `step1FourCaseWitness`,
  `step1FourCaseWitness_spec_of_mod_iff`, and `step1FourCaseWitness_spec` implementing the exact
  4-case arithmetic characterization of `main.tex` lines 403–404.
* **Anchor set `A = P ∪ L` (`extendedIPMAnchors`)**: contains `P` plus the left/right endpoints
  and first/last two Lyndon-root occurrences of every `τ`-run, with `|A| ≤ |P| + 12 * n / (5 * τ)`
  (`card_extendedIPMAnchors_le`).
* **Query algorithm (`extendedIPMQuery`)**: decides whether `P = S[p .. p') ++ a` occurs in
  `T = S[t .. t')` using at most `2` calls to `anchoredIPMProg` (correctness and complexity proved
  in `Papers.arxiv_2404_17502.ExtendedIPM`).
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section PeriodicRunTools

variable {α : Type u}

/-- Inside a periodic slice `S[l .. r)` with period `p`, equal residues modulo `p` yield equal
letters. -/
theorem periodic_getElem?_eq_of_mod_eq {S : List α} {l r p : ℕ}
    (hr : r ≤ S.length) (hper : IsPeriod (slice S l r) p)
    {i j : ℕ} (hi1 : l ≤ i) (hi2 : i < r) (hj1 : l ≤ j) (hj2 : j < r)
    (hmod : i % p = j % p) : S[i]? = S[j]? := by
  have hstep : ∀ a b, l ≤ a → a ≤ b → b < r → a % p = b % p → S[a]? = S[b]? := by
    intro a b ha hab hb habm
    have hdiff : ∀ k, a + k * p < r → S[a]? = S[a + k * p]? := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hlt
        have hkp : (k + 1) * p = k * p + p := Nat.succ_mul k p
        have h1 := ih (by have := hper.1; omega)
        have h2 := hper.2 (a + k * p - l) (by rw [slice_length S hr]; omega)
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
          ite_eq_left (by omega)] at h2
        have e1 : l + (a + k * p - l) = a + k * p := by omega
        have e2 : l + (a + k * p - l + p) = a + (k + 1) * p := by omega
        rw [e1, e2] at h2
        exact h1.trans h2
    have hdvd : p ∣ b - a := by
      have h1 := Nat.div_add_mod a p
      have h2 := Nat.div_add_mod b p
      refine ⟨b / p - a / p, ?_⟩
      have hle : a / p ≤ b / p := Nat.div_le_div_right hab
      have : p * (b / p - a / p) = p * (b / p) - p * (a / p) := Nat.mul_sub_left_distrib _ _ _
      omega
    obtain ⟨k, hk⟩ := hdvd
    have hbeq : b = a + k * p := by rw [Nat.mul_comm] at hk; omega
    rw [hbeq]
    exact hdiff k (by omega)
  rcases le_total i j with hij | hji
  · exact hstep i j hi1 hij hj2 hmod
  · exact (hstep j i hj1 hji hi2 hmod.symm).symm

/-- Every fragment `S[a .. b)` with `b - a > 3 * τ` and `minPeriod ≤ τ / 4` is contained in a
unique `τ`-run of `S`, which has the same minimum period. -/
theorem exists_unique_tauRun_containing [DecidableEq α] {S : List α} {τ a b : ℕ}
    (hb : b ≤ S.length) (hlen : 3 * τ < b - a)
    (hper : 4 * minPeriod (slice S a b) ≤ τ) :
    ∃! R : TauRun, IsTauRun S τ R.l R.r ∧ R.l ≤ a ∧ b ≤ R.r := by
  have hne : slice S a b ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hb, List.length_nil] at this; omega
  let p := minPeriod (slice S a b)
  have hp_pos : 0 < p := minPeriod_pos hne
  have hpa : IsPeriod (slice S a b) p := isPeriod_minPeriod hne
  have hτ_ge : 4 ≤ τ := by omega
  let l := extendLeft S p a a
  let r := extendRight S p (S.length - b) b
  -- Inline the exact properties of extendLeft / extendRight for full-string fuel
  have hl_prop : ∀ fuel cur, cur ≤ S.length →
      let l' := extendLeft S p fuel cur
      l' ≤ cur ∧ (∀ x, l' ≤ x → x < cur → S[x]? = S[x + p]?) ∧
      (cur ≤ fuel → 0 < l' → S[l' - 1]? ≠ S[l' - 1 + p]?) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur _
      refine ⟨le_rfl, fun _ h1 h2 => by rw [extendLeft_zero] at h1; omega,
        fun h1 h2 => by rw [extendLeft_zero] at h2; omega⟩
    | succ fuel ih =>
      intro cur hcur
      rw [extendLeft_succ]
      by_cases hc : 0 < cur ∧ S[cur - 1]? = S[cur - 1 + p]?
      · rw [ite_eq_left hc]
        obtain ⟨h1, h2, h3⟩ := ih (cur - 1) (by omega)
        refine ⟨by omega, fun x hx1 hx2 => ?_, fun hle hpos => h3 (by omega) hpos⟩
        by_cases hxeq : x = cur - 1
        · rw [hxeq]; exact hc.2
        · exact h2 x hx1 (by omega)
      · rw [ite_eq_right hc]
        refine ⟨le_rfl, fun _ h1 h2 => by omega, fun _ hpos heq => hc ⟨hpos, heq⟩⟩
  have hr_prop : ∀ fuel cur, p ≤ cur → cur ≤ S.length →
      let r' := extendRight S p fuel cur
      cur ≤ r' ∧ r' ≤ S.length ∧ (∀ x, cur ≤ x → x < r' → S[x]? = S[x - p]?) ∧
      (S.length - cur ≤ fuel → r' < S.length → S[r']? ≠ S[r' - p]?) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur _ hcur
      refine ⟨le_rfl, hcur, fun _ h1 h2 => by rw [extendRight_zero] at h2; omega,
        fun h1 h2 => by rw [extendRight_zero] at h2; omega⟩
    | succ fuel ih =>
      intro cur hpc hcur
      rw [extendRight_succ]
      by_cases hc : cur < S.length ∧ S[cur]? = S[cur - p]?
      · rw [ite_eq_left hc]
        obtain ⟨h1, h2, h3, h4⟩ := ih (cur + 1) (by omega) (by omega)
        refine ⟨by omega, h2, fun x hx1 hx2 => ?_, fun hle hlt => h4 (by omega) hlt⟩
        by_cases hxeq : x = cur
        · rw [hxeq]; exact hc.2
        · exact h3 x (by omega) hx2
      · rw [ite_eq_right hc]
        refine ⟨le_rfl, hcur, fun _ h1 h2 => by omega, fun _ hlt heq => hc ⟨hlt, heq⟩⟩
  obtain ⟨hl_le, hl_match, hl_brk⟩ := hl_prop a a (by omega)
  obtain ⟨hr_ge, hr_le, hr_match, hr_brk⟩ := hr_prop (S.length - b) b (by omega) hb
  have hper_lr : IsPeriod (slice S l r) p := by
    refine ⟨hp_pos, fun i hi_lt => ?_⟩
    rw [slice_length S hr_le] at hi_lt
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    by_cases h1 : l + i < a
    · rw [← Nat.add_assoc]; exact hl_match (l + i) (by omega) h1
    · by_cases h2 : l + i + p < b
      · have h := hpa.2 (l + i - a) (by rw [slice_length S hb]; omega)
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h
        have e1 : a + (l + i - a) = l + i := by omega
        have e2 : a + (l + i - a + p) = l + (i + p) := by omega
        rwa [e1, e2] at h
      · have h := hr_match (l + i + p) (by omega) (by omega)
        have e1 : l + i + p - p = l + i := by omega
        rw [e1] at h; rw [← Nat.add_assoc]; exact h.symm
  have hp_eq : minPeriod (slice S l r) = p := by
    apply le_antisymm (minPeriod_le_of_isPeriod hper_lr)
    have hsub : slice S a b = slice (slice S l r) (a - l) (b - l) := by
      rw [slice_slice S (by omega)]; congr 1 <;> omega
    rw [show p = minPeriod (slice S a b) from rfl, hsub]
    exact minPeriod_slice_le (by rw [slice_length S hr_le]; omega)
  have hrun : IsTauRun S τ l r := by
    refine ⟨by omega, hr_le, by omega, by rw [hp_eq]; exact hper, ?_, ?_⟩
    · intro hlpos heq
      have hne_ext : slice S (l - 1) r ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S hr_le, List.length_nil] at this; omega
      have hp_ext := isPeriod_minPeriod hne_ext
      rw [heq, hp_eq] at hp_ext
      have h0 := hp_ext.2 0 (by rw [slice_length S hr_le]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h0
      simp only [Nat.add_zero, Nat.zero_add] at h0
      exact hl_brk le_rfl hlpos h0
    · intro hrlt heq
      have hne_ext : slice S l (r + 1) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [slice_length S (by omega), List.length_nil] at this; omega
      have hp_ext := isPeriod_minPeriod hne_ext
      rw [heq, hp_eq] at hp_ext
      have h0 := hp_ext.2 (r - p - l) (by rw [slice_length S (by omega)]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h0
      have e1 : l + (r - p - l) = r - p := by omega
      have e2 : l + (r - p - l + p) = r := by omega
      rw [e1, e2] at h0
      exact hr_brk le_rfl hrlt h0.symm
  refine ⟨⟨l, r⟩, ⟨hrun, hl_le, hr_ge⟩, ?_⟩
  rintro R' ⟨hrun', hR'l, hR'r⟩
  by_contra hne'
  have hne_pair : (R'.l, R'.r) ≠ (l, r) := fun h =>
    hne' (TauRun.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hov := tauRun_overlap_le hrun' hrun hne_pair
  omega

/-- Any subfragment of a `τ`-run of length at least `2 * per(R)` has the same minimum period as
the `τ`-run itself. -/
theorem minPeriod_eq_of_sub_tauRun [DecidableEq α] {S : List α} {τ l r a b : ℕ}
    (hrun : IsTauRun S τ l r) (ha : l ≤ a) (hb : b ≤ r)
    (hlen : 2 * minPeriod (slice S l r) ≤ b - a) :
    minPeriod (slice S a b) = minPeriod (slice S l r) := by
  have hlr : l < r := hrun.1
  have hr := hrun.2.1
  let p := minPeriod (slice S l r)
  have hlen_p : 2 * p ≤ b - a := hlen
  have hneR : slice S l r ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hr, List.length_nil] at this; omega
  have hpR : IsPeriod (slice S l r) p := isPeriod_minPeriod hneR
  have hp_pos : 0 < p := hpR.1
  have hab : a < b := by omega
  have hle : minPeriod (slice S a b) ≤ p := by
    have hsub : slice S a b = slice (slice S l r) (a - l) (b - l) := by
      rw [slice_slice S (by omega)]; congr 1 <;> omega
    rw [hsub]
    exact minPeriod_slice_le (by rw [slice_length S hr]; omega)
  have hne_ab : slice S a b ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S (by omega), List.length_nil] at this; omega
  let q := minPeriod (slice S a b)
  have hq : IsPeriod (slice S a b) q := isPeriod_minPeriod hne_ab
  have hper_ab : IsPeriod (slice S a b) p := by
    have hsub : slice S a b = slice (slice S l r) (a - l) (b - l) := by
      rw [slice_slice S (by omega)]; congr 1 <;> omega
    rw [hsub]
    exact isPeriod_slice hpR (by rw [slice_length S hr]; omega)
  have hgcd_ab : IsPeriod (slice S a b) (Nat.gcd q p) := by
    apply fine_wilf hq hper_ab
    rw [slice_length S (by omega)]
    have := Nat.gcd_pos_of_pos_left p hq.1
    omega
  -- Extend period d = gcd q p to the entire run [l, r) using p-periodicity!
  let d := Nat.gcd q p
  have hd_dvd : d ∣ p := Nat.gcd_dvd_right q p
  have hd_le : d ≤ p := Nat.gcd_le_right q hpR.1
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left p hq.1
  have hper_full : IsPeriod (slice S l r) d := by
    refine ⟨hd_pos, fun i hi => ?_⟩
    rw [slice_length S hr] at hi
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    -- Map l + i into [a, a + p) mod p (since a + 2p ≤ b, image and image + d lie in [a, b))
    let rem := (l + i + p * (a / p + 1) - a) % p
    have hrem_lt : rem < p := Nat.mod_lt _ hpR.1
    have hmod1 : (a + rem) % p = (l + i) % p := by
      have h1 : (a + (l + i + p * (a / p + 1) - a)) % p = (l + i) % p := by
        have hge : a ≤ l + i + p * (a / p + 1) := by
          have := Nat.lt_mul_div_succ a hpR.1
          omega
        have heq : a + (l + i + p * (a / p + 1) - a) = l + i + p * (a / p + 1) := by omega
        rw [heq, Nat.add_mul_mod_self_left]
      simpa only [rem, Nat.add_mod, Nat.mod_mod] using h1
    have hmod2 : (a + rem + d) % p = (l + (i + d)) % p := by
      have h2 : (a + rem + d) % p = ((a + rem) % p + d % p) % p := Nat.add_mod _ _ _
      have h3 : (l + (i + d)) % p = ((l + i) % p + d % p) % p := by
        rw [← Nat.add_assoc, Nat.add_mod]
      rw [h2, h3, hmod1]
    have h1 := periodic_getElem?_eq_of_mod_eq hr hpR (by omega) (by omega)
      (by omega) (by omega) hmod1.symm
    have h2 := periodic_getElem?_eq_of_mod_eq hr hpR (by omega) (by omega)
      (by omega) (by omega) hmod2.symm
    have h3 := hgcd_ab.2 rem (by rw [slice_length S (by omega)]; omega)
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
      ite_eq_left (by omega)] at h3
    rw [← Nat.add_assoc] at h3
    exact h1.trans (h3.trans h2.symm)
  have hp_le_d : p ≤ d := minPeriod_le_of_isPeriod hper_full
  have hd_le_q : d ≤ q := Nat.gcd_le_left p hq.1
  omega

/-- The Lyndon root of a `τ`-run is primitive: no nontrivial rotation equals itself. -/
theorem lyndonRoot_primitive [LinearOrder α] {S : List α} {τ l r : ℕ}
    (hrun : IsTauRun S τ l r) :
    let L := lyndonRoot S l r
    let p := minPeriod (slice S l r)
    L.length = p ∧ ∀ Δ, 0 < Δ → Δ < p → L.rotate Δ ≠ L := by
  let p := minPeriod (slice S l r)
  have hr := hrun.2.1
  have hlen := hrun.2.2.1
  have hper := hrun.2.2.2.1
  have hneR : slice S l r ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hr, List.length_nil] at this; have := hrun.1; omega
  have hpR : IsPeriod (slice S l r) p := isPeriod_minPeriod hneR
  let w := slice S l (l + p)
  have hw_len : w.length = p := by rw [slice_length S (by omega)]; omega
  obtain ⟨δ, hδ⟩ := minRotation_is_rotation w
  have hL_len : (lyndonRoot S l r).length = p := by
    rw [lyndonRoot_eq_minRotation]
    change (minRotation w).length = p
    rw [hδ, List.length_rotate, hw_len]
  refine ⟨hL_len, fun Δ hΔ0 hΔp hrot => ?_⟩
  -- A nontrivial self-rotation of L implies w has a nontrivial self-rotation Δ!
  have hw_rot : w.rotate Δ = w := by
    have h1 : (w.rotate δ).rotate Δ = w.rotate δ := by
      have : lyndonRoot S l r = w.rotate δ := by
        rw [lyndonRoot_eq_minRotation]; exact hδ
      rwa [← this]
    rw [List.rotate_rotate, Nat.add_comm] at h1
    have h2 := congrArg (fun u => u.rotate (p - δ % p)) h1
    rw [List.rotate_rotate, List.rotate_rotate] at h2
    have hmul : p * (δ / p + 1) = p * (δ / p) + p := by rw [Nat.mul_add, Nat.mul_one]
    have hm1 : (Δ + δ + (p - δ % p)) % p = Δ := by
      have : Δ + δ + (p - δ % p) = Δ + p * (δ / p + 1) := by
        have := Nat.div_add_mod δ p
        have := Nat.mod_lt δ hpR.1
        omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hΔp]
    have hm2 : (δ + (p - δ % p)) % p = 0 := by
      have : δ + (p - δ % p) = p * (δ / p + 1) := by
        have := Nat.div_add_mod δ p
        have := Nat.mod_lt δ hpR.1
        omega
      rw [this, Nat.mul_mod_right]
    rw [← List.rotate_mod _ (Δ + δ + (p - δ % p)), ← List.rotate_mod _ (δ + (p - δ % p)),
      hw_len, hm1, hm2, List.rotate_zero] at h2
    exact h2
  -- w.rotate Δ = w implies Δ is a period of slice S l (l + 2 * p), contradicting minPeriod = p!
  have hper_2p : IsPeriod (slice S l (l + 2 * p)) Δ := by
    refine ⟨hΔ0, fun i hi => ?_⟩
    rw [slice_length S (by omega)] at hi
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    have hmod_i : S[l + i]? = w[i % p]? := by
      have h1 := periodic_getElem?_eq_of_mod_eq (i := l + i) (j := l + i % p) hr hpR
        (by omega) (by omega) (by omega) (by have := Nat.mod_lt i hpR.1; omega) (by
          rw [Nat.add_mod, Nat.add_mod l (i % p), Nat.mod_mod])
      rw [h1, slice_getElem?, ite_eq_left (by have := Nat.mod_lt i hpR.1; omega)]
    have hmod_id : S[l + (i + Δ)]? = w[(i % p + Δ) % p]? := by
      have h1 := periodic_getElem?_eq_of_mod_eq (i := l + (i + Δ)) (j := l + (i % p + Δ) % p) hr hpR
        (by omega) (by omega) (by omega) (by have := Nat.mod_lt (i % p + Δ) hpR.1; omega) (by
          calc (l + (i + Δ)) % p
              = (l % p + (i + Δ) % p) % p := Nat.add_mod _ _ _
            _ = (l % p + (i % p + Δ % p) % p) % p := by rw [Nat.add_mod i Δ]
            _ = (l % p + (i % p % p + Δ % p) % p) % p := by rw [Nat.mod_mod]
            _ = (l % p + (i % p + Δ) % p) % p := by rw [← Nat.add_mod (i % p) Δ]
            _ = (l + (i % p + Δ) % p) % p := by
                rw [Nat.add_mod l ((i % p + Δ) % p), Nat.mod_mod])
      rw [h1, slice_getElem?, ite_eq_left (by have := Nat.mod_lt (i % p + Δ) hpR.1; omega)]
    rw [hmod_i, hmod_id]
    have hget := congrArg (fun u => u[i % p]?) hw_rot
    have him : i % p < w.length := by rw [hw_len]; exact Nat.mod_lt i hpR.1
    rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; exact him), List.getElem_rotate,
      List.getElem?_eq_getElem him] at hget
    have hget' : w[(i % p + Δ) % p]? = w[i % p]? := by
      rw [List.getElem?_eq_getElem (by rw [hw_len]; exact Nat.mod_lt _ hpR.1),
        List.getElem?_eq_getElem him]
      simpa only [hw_len] using hget
    exact hget'.symm
  have hmin_2p : minPeriod (slice S l (l + 2 * p)) = p :=
    minPeriod_eq_of_sub_tauRun hrun le_rfl (by omega) (by omega)
  have hle := minPeriod_le_of_isPeriod hper_2p
  omega

/-- Inside a `τ`-run `R = [l, r)` with period `p` and first Lyndon occurrence `f`, a position
`j ∈ [l, r - p]` is an occurrence of `lyndonRoot S l r` if and only if `j % p = f % p`. -/
theorem lyndonRoot_occurs_iff_mod [LinearOrder α] {S : List α} {τ l r : ℕ}
    (hrun : IsTauRun S τ l r) {j : ℕ} (hj1 : l ≤ j) (hj2 : j + minPeriod (slice S l r) ≤ r) :
    OccursAt (lyndonRoot S l r) S j ↔
      j % minPeriod (slice S l r) = firstLyndonOcc S l r % minPeriod (slice S l r) := by
  let p := minPeriod (slice S l r)
  let L := lyndonRoot S l r
  let f := firstLyndonOcc S l r
  have hr := hrun.2.1
  have hlen := hrun.2.2.1
  have hper := hrun.2.2.2.1
  have hneR : slice S l r ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hr, List.length_nil] at this; have := hrun.1; omega
  have hpR : IsPeriod (slice S l r) p := isPeriod_minPeriod hneR
  obtain ⟨hf1, hf2, hfocc⟩ := firstLyndonOcc_spec hrun
  obtain ⟨hL_len, hL_prim⟩ := lyndonRoot_primitive hrun
  constructor
  · intro hjocc
    have hshift : slice S j (j + p) = L := by simpa [hL_len] using hjocc.2
    have hshift_f : slice S f (f + p) = L := by simpa [hL_len] using hfocc.2
    let Δ := (j + p * (f / p + 1) - f) % p
    have hΔ_lt : Δ < p := Nat.mod_lt _ hpR.1
    have hrot_eq : L.rotate Δ = L := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < p
      · rw [List.getElem?_eq_getElem (by rw [List.length_rotate, hL_len]; exact hk),
          List.getElem_rotate, List.getElem?_eq_getElem (by rw [hL_len]; exact hk)]
        have h1 : L[(k + Δ) % p]? = S[f + (k + Δ) % p]? := by
          rw [← hshift_f, slice_getElem?, ite_eq_left (by have := Nat.mod_lt (k + Δ) hpR.1; omega)]
        have h2 : L[k]? = S[j + k]? := by
          rw [← hshift, slice_getElem?, ite_eq_left (by omega)]
        have hmod : (f + (k + Δ) % p) % p = (j + k) % p := by
          have hf_le : f ≤ j + p * (f / p + 1) := by
            have := Nat.lt_mul_div_succ f hpR.1; omega
          have hadd : (f + (j + p * (f / p + 1) - f)) % p = j % p := by
            have : f + (j + p * (f / p + 1) - f) = j + p * (f / p + 1) := by omega
            rw [this, Nat.add_mul_mod_self_left]
          calc (f + (k + Δ) % p) % p
              = (f + (k + Δ)) % p := by simp only [Nat.add_mod, Nat.mod_mod]
            _ = (f + Δ + k) % p := by congr 1; omega
            _ = (f + (j + p * (f / p + 1) - f) + k) % p := by
                simp only [Δ, Nat.add_mod, Nat.mod_mod]
            _ = (j + k) % p := by rw [Nat.add_mod (f + _), hadd, ← Nat.add_mod]
        have heq_opt : S[f + (k + Δ) % p]? = S[j + k]? :=
          periodic_getElem?_eq_of_mod_eq hr hpR (by omega)
            (by have := Nat.mod_lt (k + Δ) hpR.1; omega) (by omega) (by omega) hmod
        have heq_L : L[(k + Δ) % p]? = L[k]? := h1.trans (heq_opt.trans h2.symm)
        rw [List.getElem?_eq_getElem (by rw [hL_len]; exact Nat.mod_lt _ hpR.1),
          List.getElem?_eq_getElem (by rw [hL_len]; exact hk)] at heq_L
        have hidx_eq : L[(k + Δ) % L.length]'(by rw [hL_len]; exact Nat.mod_lt _ hpR.1) =
            L[(k + Δ) % p]'(by rw [hL_len]; exact Nat.mod_lt _ hpR.1) := by
          congr 1; rw [hL_len]
        rw [hidx_eq]
        exact heq_L
      · rw [List.getElem?_eq_none (by rw [List.length_rotate, hL_len]; omega),
          List.getElem?_eq_none (by rw [hL_len]; omega)]
    have hΔ0 : Δ = 0 := by
      by_contra hne0
      exact hL_prim Δ (Nat.pos_of_ne_zero hne0) hΔ_lt hrot_eq
    have hf_le : f ≤ j + p * (f / p + 1) := by
      have := Nat.lt_mul_div_succ f hpR.1; omega
    have hadd : (f + (j + p * (f / p + 1) - f)) % p = j % p := by
      have : f + (j + p * (f / p + 1) - f) = j + p * (f / p + 1) := by omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [← hadd, Nat.add_mod]
    change (f % p + Δ) % p = f % p
    rw [hΔ0, Nat.add_zero, Nat.mod_mod]
  · intro hmod
    refine ⟨by omega, ?_⟩
    rw [hL_len]
    have hshift_f : slice S f (f + p) = L := by simpa [hL_len] using hfocc.2
    change slice S j (j + p) = L
    rw [← hshift_f]
    apply slice_eq_of_getElem? (by omega)
    intro k hk
    exact periodic_getElem?_eq_of_mod_eq hr hpR (by omega) (by omega) (by omega) (by omega)
      (by rw [Nat.add_mod, Nat.add_mod f k, hmod])

/-- If two `τ`-runs both contain a common pattern `P` of length `> 3 * τ`, they have the same
minimum period and the same Lyndon root (`main.tex` line 401). -/
theorem same_lyndonRoot_of_common_long [LinearOrder α] {S : List α} {τ l₁ r₁ l₂ r₂ : ℕ}
    (h₁ : IsTauRun S τ l₁ r₁) (h₂ : IsTauRun S τ l₂ r₂)
    {P : List α} (hPlen : 3 * τ < P.length)
    {i₁ i₂ : ℕ} (hi₁ : l₁ ≤ i₁) (hi₁' : i₁ + P.length ≤ r₁) (hocc₁ : OccursAt P S i₁)
    (hi₂ : l₂ ≤ i₂) (hi₂' : i₂ + P.length ≤ r₂) (hocc₂ : OccursAt P S i₂) :
    minPeriod (slice S l₁ r₁) = minPeriod (slice S l₂ r₂) ∧
    lyndonRoot S l₁ r₁ = lyndonRoot S l₂ r₂ := by
  have hp₁_eq : minPeriod P = minPeriod (slice S l₁ r₁) := by
    rw [← hocc₁.2]
    exact minPeriod_eq_of_sub_tauRun h₁ hi₁ hi₁' (by have := h₁.2.2.2.1; omega)
  have hp₂_eq : minPeriod P = minPeriod (slice S l₂ r₂) := by
    rw [← hocc₂.2]
    exact minPeriod_eq_of_sub_tauRun h₂ hi₂ hi₂' (by have := h₂.2.2.2.1; omega)
  have hpeq : minPeriod (slice S l₁ r₁) = minPeriod (slice S l₂ r₂) := hp₁_eq.symm.trans hp₂_eq
  refine ⟨hpeq, ?_⟩
  let p := minPeriod (slice S l₁ r₁)
  have hne₁ : slice S l₁ r₁ ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S h₁.2.1, List.length_nil] at this; have := h₁.1; omega
  have hp_pos : 0 < p := minPeriod_pos hne₁
  have hpR₁ : IsPeriod (slice S l₁ r₁) p := isPeriod_minPeriod hne₁
  have hne₂ : slice S l₂ r₂ ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S h₂.2.1, List.length_nil] at this; have := h₂.1; omega
  have hpR₂ : IsPeriod (slice S l₂ r₂) p := by
    change IsPeriod (slice S l₂ r₂) (minPeriod (slice S l₁ r₁))
    rw [hpeq]; exact isPeriod_minPeriod hne₂
  -- Every length-p slice inside a periodic run is a rotation of its length-p prefix!
  have hrot_of_slice : ∀ {l r x : ℕ}, r ≤ S.length → IsPeriod (slice S l r) p →
      l ≤ x → x + p ≤ r →
      slice S x (x + p) = (slice S l (l + p)).rotate ((x - l) % p) := by
    intro l r x hr hper hx1 hx2
    have hlen_w : (slice S l (l + p)).length = p := by rw [slice_length S (by omega)]; omega
    apply List.ext_getElem?
    intro k
    by_cases hk : k < p
    · rw [slice_getElem?, ite_eq_left (by omega)]
      conv_rhs =>
        rw [List.getElem?_eq_getElem (by rw [List.length_rotate, hlen_w]; exact hk),
          List.getElem_rotate]
      have hidx : (k + (x - l) % p) % (slice S l (l + p)).length < p := by
        rw [hlen_w]; exact Nat.mod_lt _ hp_pos
      have hget : some ((slice S l (l + p))[(k + (x - l) % p) % (slice S l (l + p)).length]'(by
            rw [hlen_w]; exact Nat.mod_lt _ hp_pos)) =
          (slice S l (l + p))[(k + (x - l) % p) % p]? := by
        rw [List.getElem?_eq_getElem (by rw [hlen_w]; exact Nat.mod_lt _ hp_pos)]
        congr 2; rw [hlen_w]
      rw [hget, slice_getElem?, ite_eq_left (by have := Nat.mod_lt (k + (x - l) % p) hp_pos; omega)]
      exact periodic_getElem?_eq_of_mod_eq hr hper (by omega) (by omega) (by omega)
        (by have := Nat.mod_lt (k + (x - l) % p) hp_pos; omega) (by
          have hxl : x = l + (x - l) := by omega
          calc (x + k) % p = (l + (x - l) + k) % p := by rw [← hxl]
            _ = (l + (k + (x - l) % p) % p) % p := by
                simp only [Nat.add_mod, Nat.mod_mod, Nat.add_comm, Nat.add_left_comm])
    · rw [slice_getElem?, ite_eq_right (by omega),
        List.getElem?_eq_none (by rw [List.length_rotate, hlen_w]; omega)]
  -- slice S i₁ (i₁ + p) = slice S i₂ (i₂ + p) since both equal P.take p!
  have hmid_eq : slice S i₁ (i₁ + p) = slice S i₂ (i₂ + p) := by
    have h1 : slice S i₁ (i₁ + p) = slice (slice S i₁ (i₁ + P.length)) 0 p := by
      rw [slice_slice S (by have := h₁.2.2.2.1; omega)]; simp only [Nat.add_zero]
    have h2 : slice S i₂ (i₂ + p) = slice (slice S i₂ (i₂ + P.length)) 0 p := by
      rw [slice_slice S (by have := h₂.2.2.2.1; omega)]; simp only [Nat.add_zero]
    rw [h1, h2, hocc₁.2, hocc₂.2]
  have hrot₁ := hrot_of_slice h₁.2.1 hpR₁ hi₁ (by have := h₁.2.2.2.1; omega)
  have hrot₂ := hrot_of_slice h₂.2.1 hpR₂ hi₂ (by have := h₂.2.2.2.1; omega)
  -- Two strings that share a common rotation have identical minRotation!
  have hmin_rot_eq : ∀ (u v : List α) (d₁ d₂ : ℕ), u.rotate d₁ = v.rotate d₂ →
      minRotation u = minRotation v := by
    intro u v d₁ d₂ huv
    have hlen_uv : u.length = v.length := by
      have := congrArg List.length huv
      simpa only [List.length_rotate] using this
    apply le_antisymm
    · obtain ⟨Δ, hΔ⟩ := minRotation_is_rotation v
      have hex : ∃ δ, v.rotate Δ = u.rotate δ := by
        rcases Nat.eq_zero_or_pos v.length with hv0 | hvpos
        · have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hv0' : v = [] := List.eq_nil_of_length_eq_zero hv0
          subst hu0; subst hv0'; exact ⟨0, by simp⟩
        · refine ⟨d₁ + (Δ + v.length * (d₂ / v.length + 1) - d₂), ?_⟩
          rw [← List.rotate_rotate, huv, List.rotate_rotate]
          have hd2 : d₂ ≤ Δ + v.length * (d₂ / v.length + 1) := by
            have := Nat.lt_mul_div_succ d₂ hvpos; omega
          have heq : d₂ + (Δ + v.length * (d₂ / v.length + 1) - d₂) =
              Δ + v.length * (d₂ / v.length + 1) := by omega
          rw [heq]
          conv_rhs => rw [← List.rotate_mod]
          rw [Nat.add_mul_mod_self_left, List.rotate_mod]
      obtain ⟨δ, hδ⟩ := hex
      rw [hΔ, hδ]
      exact minRotation_le_rotate u δ
    · obtain ⟨Δ, hΔ⟩ := minRotation_is_rotation u
      have hex : ∃ δ, u.rotate Δ = v.rotate δ := by
        rcases Nat.eq_zero_or_pos u.length with hu0 | hupos
        · have hu0' : u = [] := List.eq_nil_of_length_eq_zero hu0
          have hv0' : v = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hu0'; subst hv0'; exact ⟨0, by simp⟩
        · refine ⟨d₂ + (Δ + u.length * (d₁ / u.length + 1) - d₁), ?_⟩
          rw [← List.rotate_rotate, ← huv, List.rotate_rotate]
          have hd1 : d₁ ≤ Δ + u.length * (d₁ / u.length + 1) := by
            have := Nat.lt_mul_div_succ d₁ hupos; omega
          have heq : d₁ + (Δ + u.length * (d₁ / u.length + 1) - d₁) =
              Δ + u.length * (d₁ / u.length + 1) := by omega
          rw [heq]
          conv_rhs => rw [← List.rotate_mod]
          rw [Nat.add_mul_mod_self_left, List.rotate_mod]
      obtain ⟨δ, hδ⟩ := hex
      rw [hΔ, hδ]
      exact minRotation_le_rotate v δ
  rw [lyndonRoot_eq_minRotation, lyndonRoot_eq_minRotation, ← hpeq]
  exact hmin_rot_eq _ _ _ _ (hrot₁.symm.trans (hmid_eq.trans hrot₂))

end PeriodicRunTools

section Step1Periodic

variable {α : Type u}

/-- **Step 1 (`main.tex` lines 403–404)**: exact 4-case arithmetic decision and constant-time
witness computation when both `P` (length `pLen`, period `p`, first Lyndon offset `xP < p`) and
`T = S[t .. t')` (length `t' - t`, period `p`, first Lyndon offset `xT < p`) lie inside `τ`-runs
sharing the same Lyndon root `L` of length `p`. -/
@[expose] def step1FourCaseWitness (p t pLen tLen xP xT : ℕ) : Option ℕ :=
  let eP := (pLen - xP) / p
  let yP := (pLen - xP) % p
  let eT := (tLen - xT) / p
  let yT := (tLen - xT) % p
  if (eP = eT ∧ xP ≤ xT ∧ yP ≤ yT) ∨ (eP + 1 = eT ∧ xP ≤ xT) then
    some (t + (xT - xP))
  else if (eP + 1 = eT ∧ yP ≤ yT) ∨ (eP + 2 ≤ eT) then
    some (t + (xT + p - xP))
  else
    none

/-- Abstract arithmetic soundness and completeness of `step1FourCaseWitness`: for any predicate
`Pred : ℕ → Prop` on positions `j ∈ [t, t' - pLen]` that holds iff `(j + xP) % p = fT % p`,
`step1FourCaseWitness p t pLen (t' - t) xP xT` returns `some j` iff some valid `j` satisfies
`Pred j`, and any returned `j` satisfies `t ≤ j`, `j + pLen ≤ t'`, and `Pred j`. -/
theorem step1FourCaseWitness_spec_of_mod_iff {p t t' pLen xP xT fT : ℕ}
    (hp_pos : 0 < p) (hxP_lt : xP < p) (hxT_lt : xT < p)
    (hxP_le : xP ≤ pLen) (hxT_le : xT ≤ t' - t) (ht_le : t ≤ t')
    (hmod_T : (t + xT) % p = fT % p)
    {Pred : ℕ → Prop}
    (hocc_iff_mod : ∀ j, t ≤ j → j + pLen ≤ t' → (Pred j ↔ (j + xP) % p = fT % p)) :
    let res := step1FourCaseWitness p t pLen (t' - t) xP xT
    (∀ j, res = some j → t ≤ j ∧ j + pLen ≤ t' ∧ Pred j) ∧
    (res = none → ∀ j, t ≤ j → j + pLen ≤ t' → ¬ Pred j) := by
  dsimp only [step1FourCaseWitness]
  set eP := (pLen - xP) / p
  set yP := (pLen - xP) % p
  set eT := (t' - t - xT) / p
  set yT := (t' - t - xT) % p
  have hP_decomp : pLen = xP + eP * p + yP := by
    have h1 : p * eP + yP = pLen - xP := Nat.div_add_mod (pLen - xP) p
    have h2 : p * eP = eP * p := Nat.mul_comm p eP
    omega
  have hT_decomp : t' - t = xT + eT * p + yT := by
    have h1 : p * eT + yT = t' - t - xT := Nat.div_add_mod (t' - t - xT) p
    have h2 : p * eT = eT * p := Nat.mul_comm p eT
    omega
  have hyP_lt : yP < p := Nat.mod_lt _ hp_pos
  have hyT_lt : yT < p := Nat.mod_lt _ hp_pos
  split_ifs with h12 h34
  · refine ⟨fun j hj => ?_, fun h => absurd h (by simp)⟩
    have hj_eq : j = t + (xT - xP) := (Option.some.inj hj).symm
    subst hj_eq
    have hfit : t + (xT - xP) + pLen ≤ t' := by
      rcases h12 with ⟨he, hx, hy⟩ | ⟨he, hx⟩
      · rw [he] at hP_decomp; omega
      · have : eT * p = eP * p + p := by rw [← he, Nat.add_mul, Nat.one_mul]
        omega
    have hmod_j : (t + (xT - xP) + xP) % p = fT % p := by
      have hx : xP ≤ xT := by rcases h12 with ⟨_, hx, _⟩ | ⟨_, hx⟩ <;> exact hx
      have : t + (xT - xP) + xP = t + xT := by omega
      rwa [this]
    exact ⟨by omega, hfit, (hocc_iff_mod _ (by omega) hfit).mpr hmod_j⟩
  · refine ⟨fun j hj => ?_, fun h => absurd h (by simp)⟩
    have hj_eq : j = t + (xT + p - xP) := (Option.some.inj hj).symm
    subst hj_eq
    have hfit : t + (xT + p - xP) + pLen ≤ t' := by
      rcases h34 with ⟨he, hy⟩ | he
      · have : eT * p = eP * p + p := by rw [← he, Nat.add_mul, Nat.one_mul]
        omega
      · have : (eP + 2) * p ≤ eT * p := Nat.mul_le_mul_right p he
        have : (eP + 2) * p = eP * p + 2 * p := by ring
        omega
    have hmod_j : (t + (xT + p - xP) + xP) % p = fT % p := by
      have : t + (xT + p - xP) + xP = t + xT + p := by omega
      rw [this, Nat.add_mod_right]; exact hmod_T
    exact ⟨by omega, hfit, (hocc_iff_mod _ (by omega) hfit).mpr hmod_j⟩
  · refine ⟨fun _ h => absurd h (by simp), fun _ j hj1 hj2 hjocc => ?_⟩
    have hmod_j := (hocc_iff_mod j hj1 hj2).mp hjocc
    have hmod_δ : (j - t + xP) % p = xT := by
      have h1 : (t + (j - t + xP)) % p = (t + xT) % p := by
        have : t + (j - t + xP) = j + xP := by omega
        rw [this, hmod_j, hmod_T]
      have h2 : (j - t + xP) % p = xT % p := by
        have hlt1 := Nat.mod_lt (j - t + xP) hp_pos
        have hlt2 := Nat.mod_lt xT hp_pos
        have hlt3 := Nat.mod_lt t hp_pos
        rw [Nat.add_mod, Nat.add_mod t xT] at h1
        by_contra hne
        have hsub : ∀ u v c : ℕ, u < p → v < p → c < p → (c + u) % p = (c + v) % p → u = v := by
          intro u v c hu hv hc heq
          by_cases h1 : c + u < p <;> by_cases h2 : c + v < p
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        exact hne (hsub _ _ _ hlt1 hlt2 hlt3 h1)
      rw [h2, Nat.mod_eq_of_lt hxT_lt]
    set m := (j - t + xP) / p
    have hm_eq : j - t + xP = xT + m * p := by
      have h1 : p * m + (j - t + xP) % p = j - t + xP := Nat.div_add_mod (j - t + xP) p
      have h2 : p * m = m * p := Nat.mul_comm p m
      omega
    have hfit_m : m * p + eP * p + yP ≤ eT * p + yT := by omega
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hx : xP ≤ xT := by rw [hm0, Nat.zero_mul, Nat.add_zero] at hm_eq; omega
      have hfit0 : eP * p + yP ≤ eT * p + yT := by
        rw [hm0, Nat.zero_mul, Nat.zero_add] at hfit_m; exact hfit_m
      by_cases he : eP = eT
      · exact h12 (Or.inl ⟨he, hx, by rw [he] at hfit0; omega⟩)
      · by_cases he1 : eP + 1 = eT
        · exact h12 (Or.inr ⟨he1, hx⟩)
        · have hge2 : eP + 2 ≤ eT := by
            by_contra hlt
            have hle : eT < eP := by omega
            have : eT * p + p ≤ eP * p := by
              have : (eT + 1) * p ≤ eP * p := Nat.mul_le_mul_right p (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; exact this
            omega
          exact h34 (Or.inr hge2)
    · have hfit1 : (eP + 1) * p + yP ≤ eT * p + yT := by
        have : p ≤ m * p := Nat.le_mul_of_pos_left p hmpos
        rw [Nat.add_mul, Nat.one_mul]; omega
      by_cases he1 : eP + 1 = eT
      · exact h34 (Or.inl ⟨he1, by rw [he1] at hfit1; omega⟩)
      · have hge2 : eP + 2 ≤ eT := by
          by_contra hlt
          have hle : eT ≤ eP := by omega
          have : eT * p + p ≤ (eP + 1) * p := by
            have : (eT + 1) * p ≤ (eP + 1) * p := Nat.mul_le_mul_right p (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; exact this
          omega
        exact h34 (Or.inr hge2)

/-- Modular alignment characterization inside two `τ`-runs sharing the same Lyndon root:
`P` occurs at `j ∈ [t, t' - |P|]` if and only if `(j + xP) % p = fT % p`. -/
theorem step1_occursAt_iff_mod [LinearOrder α] {S : List α} {τ lP rP lT rT t t' : ℕ}
    (hRP : IsTauRun S τ lP rP) (hRT : IsTauRun S τ lT rT)
    (hroot : lyndonRoot S lP rP = lyndonRoot S lT rT)
    (hp_eq : minPeriod (slice S lP rP) = minPeriod (slice S lT rT))
    {P : List α} (hP_len : 3 * τ < P.length)
    {iP : ℕ} (hiP1 : lP ≤ iP) (hiP2 : iP + P.length ≤ rP) (hP_occ : OccursAt P S iP)
    (ht1 : lT ≤ t) (ht2 : t' ≤ rT) :
    let p := minPeriod (slice S lP rP)
    let fP := firstLyndonOcc S lP rP
    let fT := firstLyndonOcc S lT rT
    let xP := (fP + p * (iP / p + 1) - iP) % p
    ∀ j, t ≤ j → j + P.length ≤ t' → (OccursAt P S j ↔ (j + xP) % p = fT % p) := by
  dsimp only
  let p := minPeriod (slice S lP rP)
  let fP := firstLyndonOcc S lP rP
  let fT := firstLyndonOcc S lT rT
  have hneP : slice S lP rP ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hRP.2.1, List.length_nil] at this; have := hRP.1; omega
  have hp_pos : 0 < p := minPeriod_pos hneP
  have hpRP : IsPeriod (slice S lP rP) p := isPeriod_minPeriod hneP
  have hneT : slice S lT rT ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hRT.2.1, List.length_nil] at this; have := hRT.1; omega
  have hpRT : IsPeriod (slice S lT rT) p := by
    change IsPeriod (slice S lT rT) (minPeriod (slice S lP rP))
    rw [hp_eq]; exact isPeriod_minPeriod hneT
  have h4p : 4 * p ≤ τ := hRP.2.2.2.1
  let xP := (fP + p * (iP / p + 1) - iP) % p
  have hxP_lt : xP < p := Nat.mod_lt _ hp_pos
  have hmod_P : (iP + xP) % p = fP % p := by
    have hge : iP ≤ fP + p * (iP / p + 1) := by have := Nat.lt_mul_div_succ iP hp_pos; omega
    have h1 : (iP + (fP + p * (iP / p + 1) - iP)) % p = fP % p := by
      have : iP + (fP + p * (iP / p + 1) - iP) = fP + p * (iP / p + 1) := by omega
      rw [this, Nat.add_mul_mod_self_left]
    simpa only [xP, Nat.add_mod, Nat.mod_mod] using h1
  intro j hj1 hj2
  constructor
  · intro hjocc
    have hL_in_P : OccursAt (lyndonRoot S lP rP) S (iP + xP) :=
      (lyndonRoot_occurs_iff_mod hRP (by omega) (by omega)).mpr hmod_P
    have hL_len : (lyndonRoot S lP rP).length = p := (lyndonRoot_primitive hRP).1
    have hsub_eq : slice S (j + xP) (j + xP + p) = slice S (iP + xP) (iP + xP + p) := by
      have h1 : slice S (j + xP) (j + xP + p) = slice (slice S j (j + P.length)) xP (xP + p) := by
        rw [slice_slice S (by omega), Nat.add_assoc]
      have h2 : slice S (iP + xP) (iP + xP + p) =
          slice (slice S iP (iP + P.length)) xP (xP + p) := by
        rw [slice_slice S (by omega), Nat.add_assoc]
      rw [h1, h2, hjocc.2, hP_occ.2]
    have hL_in_T : OccursAt (lyndonRoot S lT rT) S (j + xP) := by
      rw [← hroot]
      refine ⟨by have := hRT.2.1; omega, ?_⟩
      rw [hL_len, hsub_eq]
      simpa [hL_len] using hL_in_P.2
    have := (lyndonRoot_occurs_iff_mod hRT (by omega) (by rw [← hp_eq]; omega)).mp hL_in_T
    rwa [← hp_eq] at this
  · intro hmod_j
    refine ⟨by have := hRT.2.1; omega, ?_⟩
    rw [← hP_occ.2]
    apply slice_eq_of_getElem? (by rw [slice_length S (by have := hRP.2.1; omega)]; omega)
    intro k hk
    rw [slice_length S (by have := hRP.2.1; omega)] at hk
    obtain ⟨hfP1, hfP2, hfPocc⟩ := firstLyndonOcc_spec hRP
    obtain ⟨hfT1, hfT2, hfTocc⟩ := firstLyndonOcc_spec hRT
    have hL_len : (lyndonRoot S lP rP).length = p := (lyndonRoot_primitive hRP).1
    let r := (k + p * (xP / p + 1) - xP) % p
    have hr_lt : r < p := Nat.mod_lt _ hp_pos
    have hxP_le : xP ≤ k + p * (xP / p + 1) := by
      have := Nat.lt_mul_div_succ xP hp_pos; omega
    have hr_add : (xP + r) % p = k % p := by
      have h1 : (xP + (k + p * (xP / p + 1) - xP)) % p = k % p := by
        have : xP + (k + p * (xP / p + 1) - xP) = k + p * (xP / p + 1) := by omega
        rw [this, Nat.add_mul_mod_self_left]
      simpa only [r, Nat.add_mod, Nat.mod_mod] using h1
    have hT_eq : S[j + k]? = S[fT + r]? := by
      apply periodic_getElem?_eq_of_mod_eq hRT.2.1 hpRT (by omega) (by omega)
        (by omega) (by omega)
      calc (j + k) % p = (j % p + (xP + r) % p) % p := by rw [Nat.add_mod, ← hr_add]
        _ = (j + (xP + r)) % p := (Nat.add_mod j (xP + r) p).symm
        _ = ((j + xP) + r) % p := by rw [Nat.add_assoc]
        _ = ((j + xP) % p + r % p) % p := Nat.add_mod _ _ _
        _ = (fT + r) % p := by rw [hmod_j, ← Nat.add_mod]
    have hP_eq : S[iP + k]? = S[fP + r]? := by
      apply periodic_getElem?_eq_of_mod_eq hRP.2.1 hpRP (by omega) (by omega)
        (by omega) (by omega)
      calc (iP + k) % p = (iP % p + (xP + r) % p) % p := by rw [Nat.add_mod, ← hr_add]
        _ = (iP + (xP + r)) % p := (Nat.add_mod iP (xP + r) p).symm
        _ = ((iP + xP) + r) % p := by rw [Nat.add_assoc]
        _ = ((iP + xP) % p + r % p) % p := Nat.add_mod _ _ _
        _ = (fP + r) % p := by rw [hmod_P, ← Nat.add_mod]
    have hL_eq : S[fT + r]? = S[fP + r]? := by
      have h1 : slice S fP (fP + p) = slice S fT (fT + p) := by
        have ha : slice S fP (fP + p) = lyndonRoot S lP rP := by simpa [hL_len] using hfPocc.2
        have hb : slice S fT (fT + p) = lyndonRoot S lT rT := by
          have hL_lenT : (lyndonRoot S lT rT).length = p := by rw [← hroot]; exact hL_len
          simpa [hL_lenT] using hfTocc.2
        rw [ha, hb, hroot]
      have hget := congrArg (fun l => l[r]?) h1
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
      exact hget.symm
    exact hT_eq.trans (hL_eq.trans hP_eq.symm)

/-- **Step 1 (`main.tex` lines 396–404) correctness**: when `P` occurs in a `τ`-run `R_P` and
`T = S[t .. t')` lies in a `τ`-run `R_T` with the same Lyndon root of length `p`,
`step1FourCaseWitness` returns `some j` iff `P` occurs in `S[t .. t')`, and any returned `j`
is an exact occurrence in `[t, t' - |P|]`. -/
theorem step1FourCaseWitness_spec [LinearOrder α] {S : List α} {τ lP rP lT rT t t' : ℕ}
    (hRP : IsTauRun S τ lP rP) (hRT : IsTauRun S τ lT rT)
    (hroot : lyndonRoot S lP rP = lyndonRoot S lT rT)
    (hp_eq : minPeriod (slice S lP rP) = minPeriod (slice S lT rT))
    {P : List α} (hP_len : 3 * τ < P.length)
    {iP : ℕ} (hiP1 : lP ≤ iP) (hiP2 : iP + P.length ≤ rP) (hP_occ : OccursAt P S iP)
    (ht1 : lT ≤ t) (ht2 : t' ≤ rT) (hT_len : 3 * τ < t' - t) :
    let p := minPeriod (slice S lP rP)
    let fP := firstLyndonOcc S lP rP
    let fT := firstLyndonOcc S lT rT
    let xP := (fP + p * (iP / p + 1) - iP) % p
    let xT := (fT + p * (t / p + 1) - t) % p
    let res := step1FourCaseWitness p t P.length (t' - t) xP xT
    (∀ j, res = some j → t ≤ j ∧ j + P.length ≤ t' ∧ OccursAt P S j) ∧
    (res = none → ∀ j, t ≤ j → j + P.length ≤ t' → ¬ OccursAt P S j) := by
  let p := minPeriod (slice S lP rP)
  let fP := firstLyndonOcc S lP rP
  let fT := firstLyndonOcc S lT rT
  have hneP : slice S lP rP ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hRP.2.1, List.length_nil] at this; have := hRP.1; omega
  have hp_pos : 0 < p := minPeriod_pos hneP
  have h4p : 4 * p ≤ τ := hRP.2.2.2.1
  let xP := (fP + p * (iP / p + 1) - iP) % p
  let xT := (fT + p * (t / p + 1) - t) % p
  have hxP_lt : xP < p := Nat.mod_lt _ hp_pos
  have hxT_lt : xT < p := Nat.mod_lt _ hp_pos
  have hmod_T : (t + xT) % p = fT % p := by
    have hge : t ≤ fT + p * (t / p + 1) := by have := Nat.lt_mul_div_succ t hp_pos; omega
    have h1 : (t + (fT + p * (t / p + 1) - t)) % p = fT % p := by
      have : t + (fT + p * (t / p + 1) - t) = fT + p * (t / p + 1) := by omega
      rw [this, Nat.add_mul_mod_self_left]
    simpa only [xT, Nat.add_mod, Nat.mod_mod] using h1
  exact step1FourCaseWitness_spec_of_mod_iff hp_pos hxP_lt hxT_lt
    (by omega) (by omega) (by omega) hmod_T
    (step1_occursAt_iff_mod hRP hRT hroot hp_eq hP_len hiP1 hiP2 hP_occ ht1 ht2)

end Step1Periodic

section ExtendedIPMDataStructure

variable {α : Type u}

/-- Anchors contributed by a single `τ`-run `info`: left endpoint `l`, right endpoint `r`,
first two Lyndon-root occurrences `f, f + p`, and last two Lyndon-root occurrences
`lastL, lastL - p` (`main.tex` line 391, repaired to include `l` as well as `r`). -/
@[expose] def runAnchors (info : TauRunInfo α) : Finset ℕ :=
  let l := info.run.l
  let r := info.run.r
  let p := info.period
  let f := info.firstLyndonPos
  let lastL := f + ((r - f) / p - 1) * p
  {l, r, f, f + p, lastL, lastL - p}

/-- Combined anchor set `A = P ∪ L` for Theorem 3.7 (`main.tex` lines 391–392). -/
@[expose] noncomputable def extendedIPMAnchors [LinearOrder α] (S : List α) (τ : ℕ) (P : Finset ℕ) :
    Finset ℕ :=
  P ∪ (computeTauRuns S τ P).biUnion runAnchors

theorem extendedIPMAnchors_le [LinearOrder α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    (hP : IsTauPartitioningSet S τ P) (havoid : HasPeriodicAvoidance S τ P) :
    ∀ y ∈ extendedIPMAnchors S τ P, y ≤ S.length := by
  intro y hy
  simp only [extendedIPMAnchors, Finset.mem_union, Finset.mem_biUnion] at hy
  rcases hy with hyP | ⟨info, hinfo, hyR⟩
  · exact le_of_lt (hP.subset_range y hyP)
  · obtain ⟨hrun, hpeq, _, hfeq⟩ := (computeTauRuns_spec hP havoid info).mp hinfo
    obtain ⟨hf1, hf2, _⟩ := firstLyndonOcc_spec hrun
    have h4p : 4 * info.period ≤ τ := by rw [hpeq]; exact hrun.2.2.2.1
    have h3τ : 3 * τ < info.run.r - info.run.l := hrun.2.2.1
    have hr_le : info.run.r ≤ S.length := hrun.2.1
    have hne : slice S info.run.l info.run.r ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [slice_length S hr_le, List.length_nil] at this; have := hrun.1; omega
    have hp_pos : 0 < info.period := by rw [hpeq]; exact minPeriod_pos hne
    have hdiv_ge : 1 ≤ (info.run.r - info.firstLyndonPos) / info.period := by
      apply (Nat.le_div_iff_mul_le hp_pos).mpr
      rw [Nat.one_mul]; rw [hfeq, hpeq] at *; omega
    have hmul_le : ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period ≤
        info.run.r - info.firstLyndonPos := by
      have h1 := Nat.div_mul_le_self (info.run.r - info.firstLyndonPos) info.period
      have h2 : ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period ≤
          ((info.run.r - info.firstLyndonPos) / info.period) * info.period :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
      exact h2.trans h1
    simp only [runAnchors, Finset.mem_insert, Finset.mem_singleton] at hyR
    rcases hyR with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hfeq, hpeq] at *; omega)

/-- Size bound on `extendedIPMAnchors`: `|A| ≤ |P| + 6 * (2 * n / (5 * τ)) = O(n / τ)`. -/
theorem card_extendedIPMAnchors_le [LinearOrder α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    (hP : IsTauPartitioningSet S τ P) (havoid : HasPeriodicAvoidance S τ P) :
    (extendedIPMAnchors S τ P).card ≤ P.card + 6 * (2 * S.length / (5 * τ)) := by
  have hτ : 1 ≤ τ := by have := hP.tau_ge; omega
  have hruns_card : (computeTauRuns S τ P).card ≤ (tauRunsFinset S τ).card := by
    have hinj : Set.InjOn TauRunInfo.run (computeTauRuns S τ P : Set (TauRunInfo α)) := by
      intro a ha b hb hab
      obtain ⟨_, ha1, ha2, ha3⟩ := (computeTauRuns_spec hP havoid a).mp ha
      obtain ⟨_, hb1, hb2, hb3⟩ := (computeTauRuns_spec hP havoid b).mp hb
      exact TauRunInfo.ext hab (by rw [ha1, hb1, hab]) (by rw [ha2, hb2, hab])
        (by rw [ha3, hb3, hab])
    have hsub : (computeTauRuns S τ P).image TauRunInfo.run ⊆ tauRunsFinset S τ := by
      intro R hR
      obtain ⟨info, hinfo, rfl⟩ := Finset.mem_image.mp hR
      exact mem_tauRunsFinset_iff.mpr ((computeTauRuns_spec hP havoid info).mp hinfo).1
    calc (computeTauRuns S τ P).card
        = ((computeTauRuns S τ P).image TauRunInfo.run).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (tauRunsFinset S τ).card := Finset.card_le_card hsub
  have hrunAnchors_card : ∀ info : TauRunInfo α, (runAnchors info).card ≤ 6 := by
    intro info
    dsimp only [runAnchors]
    calc ({info.run.l, info.run.r, info.firstLyndonPos, info.firstLyndonPos + info.period,
            info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period,
            info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period -
              info.period} : Finset ℕ).card
        ≤ ({info.run.r, info.firstLyndonPos, info.firstLyndonPos + info.period,
            info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period,
            info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period -
              info.period} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({info.firstLyndonPos, info.firstLyndonPos + info.period,
            info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period,
            info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period -
              info.period} : Finset ℕ).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({info.firstLyndonPos + info.period,
            info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period,
            info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period -
              info.period} : Finset ℕ).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ ≤ ({info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period,
            info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period -
              info.period} : Finset ℕ).card + 1 + 1 + 1 + 1 :=
          Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1
      _ ≤ ({info.firstLyndonPos +
              ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period -
              info.period} : Finset ℕ).card + 1 + 1 + 1 + 1 + 1 :=
          Nat.add_le_add_right
            (Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1) 1
      _ = 6 := by simp
  calc (extendedIPMAnchors S τ P).card
      ≤ P.card + ((computeTauRuns S τ P).biUnion runAnchors).card := Finset.card_union_le _ _
    _ ≤ P.card + ∑ info ∈ computeTauRuns S τ P, (runAnchors info).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ P.card + ∑ _info ∈ computeTauRuns S τ P, 6 :=
          Nat.add_le_add_left (Finset.sum_le_sum fun info _ => hrunAnchors_card info) _
    _ = P.card + (computeTauRuns S τ P).card * 6 := by simp [Finset.sum_const]
    _ ≤ P.card + 6 * (2 * S.length / (5 * τ)) := by
          have := card_tauRuns_le S hτ
          omega

theorem mem_runAnchors_l {info : TauRunInfo α} : info.run.l ∈ runAnchors info := by
  simp [runAnchors]

theorem mem_runAnchors_r {info : TauRunInfo α} : info.run.r ∈ runAnchors info := by
  simp [runAnchors]

theorem mem_runAnchors_f {info : TauRunInfo α} : info.firstLyndonPos ∈ runAnchors info := by
  simp [runAnchors]

theorem mem_runAnchors_fp {info : TauRunInfo α} :
    info.firstLyndonPos + info.period ∈ runAnchors info := by
  simp [runAnchors]

theorem mem_runAnchors_last {info : TauRunInfo α} :
    info.firstLyndonPos + ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period ∈
      runAnchors info := by
  simp [runAnchors]

theorem mem_runAnchors_last_sub {info : TauRunInfo α} :
    info.firstLyndonPos + ((info.run.r - info.firstLyndonPos) / info.period - 1) * info.period -
      info.period ∈ runAnchors info := by
  simp [runAnchors]

/-- Helper executing a single Lemma 3.1 `anchoredIPMProg` call on `(S, A)`. -/
@[expose] noncomputable def runAnchored [LinearOrder α] (S : List α) (A : Finset ℕ)
    (q : AnchoredIPMQuery α) : Option ℕ :=
  evalAnchoredOps (concreteAnchoredOracle S A) (anchoredIPMProg q)

/-- **Theorem 3.7 (`\label{thm:long-ipm}`, query algorithm)**:
given string `S`, parameter `τ` (`ℓ ≥ 5τ`, `τ ≥ 4`), `τ`-partitioning set `P` with periodic
avoidance, and extended query `(p, p', t, t', a)` with `|S[p .. p') ++ a| > 5 * τ`,
decides whether `P_ext = S[p .. p') ++ a` occurs in `T = S[t .. t')` and returns a witness
position `j ∈ [t, t' - |P_ext|]` using at most `2` calls to `anchoredIPMProg`. -/
@[expose] noncomputable def extendedIPMQuery [LinearOrder α] (S : List α) (τ : ℕ) (P : Finset ℕ)
    (p p' t t' : ℕ) (a : Option α) : Option ℕ :=
  let Pext := extendedPattern S p p' a
  let A := extendedIPMAnchors S τ P
  let runs := computeTauRuns S τ P
  if t + Pext.length ≤ t' then
    -- Step 1: check whether T has period ≤ τ / 4 (i.e., lies in a τ-run R_T)
    let T_runs := runs.filter fun info => info.run.l ≤ t ∧ t' ≤ info.run.r
    if hT : T_runs.Nonempty then
      -- T is periodic; P_ext can only occur in T if P_ext also has period ≤ τ / 4!
      let infoT := hT.choose
      let P_runs := runs.filter fun info => info.run.l ≤ p ∧ p' ≤ info.run.r
      if hP : P_runs.Nonempty then
        let infoP := hP.choose
        let perP := infoP.period
        -- Check whether appended letter a preserves period perP
        @dite _ (match a with | none => True | some c => S[p' - perP]? = some c)
          (Classical.propDecidable _)
          (fun _ =>
            if infoP.lyndonRoot = infoT.lyndonRoot ∧ infoP.period = infoT.period then
              let xP := (infoP.firstLyndonPos + perP * (p / perP + 1) - p) % perP
              let xT := (infoT.firstLyndonPos + perP * (t / perP + 1) - t) % perP
              step1FourCaseWitness perP t Pext.length (t' - t) xP xT
            else none)
          (fun _ => none)
      else none
    else
      -- Step 2: per(T) > τ / 4. Test Case I on shifted core S[p + τ .. p + 4 * τ + 1)!
      let coreAnchors := P.filter fun x => p + τ < x ∧ x < p + 4 * τ
      if hI : coreAnchors.Nonempty then
        -- Case I: use x ∈ (p + τ, p + 4 * τ) ∩ P (Property (a) guarantees anchor transfer!)
        let x := coreAnchors.min' hI
        runAnchored S A ⟨p, x, p', t, t', a⟩
      else
        -- Case II: core S[p + τ .. p + 4 * τ + 1) is P-free hence periodic with period ≤ τ / 4,
        -- so it lies in a unique τ-run infoR!
        let R_runs := runs.filter fun info => info.run.l ≤ p + τ ∧ p + 4 * τ + 1 ≤ info.run.r
        if hR : R_runs.Nonempty then
          let infoR := hR.choose
          let perR := infoR.period
          if infoR.run.r < p' then
            -- Subcase II(a1): R ends strictly inside S[p .. p') -> anchor at infoR.run.r
            runAnchored S A ⟨p, infoR.run.r, p', t, t', a⟩
          else if p < infoR.run.l then
            -- Subcase II(a2): R starts strictly inside S[p .. p') -> anchor at infoR.run.l
            runAnchored S A ⟨p, infoR.run.l, p', t, t', a⟩
          else
            -- Now infoR.run.l ≤ p ∧ p' ≤ infoR.run.r, so S[p .. p') is periodic with period perR
            @dite _ (match a with | none => False | some c => S[p' - perR]? ≠ some c)
              (Classical.propDecidable _)
              (fun _ =>
                -- Subcase II(a3): a breaks periodicity at p' -> lookup Q_L run ending with S[p..p')
                let QL := runs.filter fun info =>
                  info.run.l + (p' - p) ≤ info.run.r ∧
                  slice S (info.run.r - (p' - p)) info.run.r = slice S p p'
                if hQ : QL.Nonempty then
                  let infoQ := hQ.choose
                  let q := infoQ.run.r - (p' - p)
                  let q' := infoQ.run.r
                  runAnchored S A ⟨q, q', q', t, t', a⟩
                else none)
              (fun _ =>
                -- Subcase II(b): entire P_ext has period perR ≤ τ / 4!
                let occRuns := @Finset.filter _
                  (fun info : TauRunInfo α =>
                    ∃ p0, info.run.l ≤ p0 ∧ p0 + Pext.length ≤ info.run.r ∧ OccursAt Pext S p0)
                  (Classical.decPred _) runs
                if hO : occRuns.Nonempty then
                  let info0 := hO.choose
                  let p0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
                    hO.choose_spec).2.choose
                  let per0 := info0.period
                  let f0 := info0.firstLyndonPos
                  let p1 := info0.run.l + (p0 - info0.run.l) % per0
                  let off1 := (f0 + per0 * (p1 / per0 + 1) - p1) % per0
                  let q1 := p1 + off1
                  let p2 := p0 + ((info0.run.r - (p0 + Pext.length)) / per0) * per0
                  let last0 := f0 + ((info0.run.r - f0) / per0 - 1) * per0
                  let q2 := if last0 + per0 ≤ p2 + Pext.length then last0 else last0 - per0
                  match runAnchored S A ⟨p1, q1, p1 + Pext.length, t, t', none⟩ with
                  | some j => some j
                  | none => runAnchored S A ⟨p2, q2, p2 + Pext.length, t, t', none⟩
                else none)
        else none
  else none

theorem extendedIPMQuery_of_not_fit [LinearOrder α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    {p p' t t' : ℕ} {a : Option α} (h : ¬ t + (extendedPattern S p p' a).length ≤ t') :
    extendedIPMQuery S τ P p p' t t' a = none := by
  dsimp only [extendedIPMQuery]; exact ite_eq_right h

theorem extendedIPMQuery_of_step1 [LinearOrder α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    {p p' t t' : ℕ} {a : Option α}
    (hfit : t + (extendedPattern S p p' a).length ≤ t')
    (hT : ((computeTauRuns S τ P).filter fun info => info.run.l ≤ t ∧ t' ≤ info.run.r).Nonempty) :
    extendedIPMQuery S τ P p p' t t' a =
      let Pext := extendedPattern S p p' a
      let runs := computeTauRuns S τ P
      let infoT := hT.choose
      let P_runs := runs.filter fun info => info.run.l ≤ p ∧ p' ≤ info.run.r
      if hP : P_runs.Nonempty then
        let infoP := hP.choose
        let perP := infoP.period
        @dite _ (match a with | none => True | some c => S[p' - perP]? = some c)
          (Classical.propDecidable _)
          (fun _ =>
            if infoP.lyndonRoot = infoT.lyndonRoot ∧ infoP.period = infoT.period then
              let xP := (infoP.firstLyndonPos + perP * (p / perP + 1) - p) % perP
              let xT := (infoT.firstLyndonPos + perP * (t / perP + 1) - t) % perP
              step1FourCaseWitness perP t Pext.length (t' - t) xP xT
            else none)
          (fun _ => none)
      else none := by
  dsimp only [extendedIPMQuery]
  rw [ite_eq_left hfit, dite_eq_left hT]

theorem extendedIPMQuery_of_step2 [LinearOrder α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    {p p' t t' : ℕ} {a : Option α}
    (hfit : t + (extendedPattern S p p' a).length ≤ t')
    (hT : ¬ ((computeTauRuns S τ P).filter fun info =>
        info.run.l ≤ t ∧ t' ≤ info.run.r).Nonempty) :
    extendedIPMQuery S τ P p p' t t' a =
      let Pext := extendedPattern S p p' a
      let A := extendedIPMAnchors S τ P
      let runs := computeTauRuns S τ P
      let coreAnchors := P.filter fun x => p + τ < x ∧ x < p + 4 * τ
      if hI : coreAnchors.Nonempty then
        let x := coreAnchors.min' hI
        runAnchored S A ⟨p, x, p', t, t', a⟩
      else
        let R_runs := runs.filter fun info => info.run.l ≤ p + τ ∧ p + 4 * τ + 1 ≤ info.run.r
        if hR : R_runs.Nonempty then
          let infoR := hR.choose
          let perR := infoR.period
          if infoR.run.r < p' then
            runAnchored S A ⟨p, infoR.run.r, p', t, t', a⟩
          else if p < infoR.run.l then
            runAnchored S A ⟨p, infoR.run.l, p', t, t', a⟩
          else
            @dite _ (match a with | none => False | some c => S[p' - perR]? ≠ some c)
              (Classical.propDecidable _)
              (fun _ =>
                let QL := runs.filter fun info =>
                  info.run.l + (p' - p) ≤ info.run.r ∧
                  slice S (info.run.r - (p' - p)) info.run.r = slice S p p'
                if hQ : QL.Nonempty then
                  let infoQ := hQ.choose
                  let q := infoQ.run.r - (p' - p)
                  let q' := infoQ.run.r
                  runAnchored S A ⟨q, q', q', t, t', a⟩
                else none)
              (fun _ =>
                let occRuns := @Finset.filter _
                  (fun info : TauRunInfo α =>
                    ∃ p0, info.run.l ≤ p0 ∧ p0 + Pext.length ≤ info.run.r ∧ OccursAt Pext S p0)
                  (Classical.decPred _) runs
                if hO : occRuns.Nonempty then
                  let info0 := hO.choose
                  let p0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
                    hO.choose_spec).2.choose
                  let per0 := info0.period
                  let f0 := info0.firstLyndonPos
                  let p1 := info0.run.l + (p0 - info0.run.l) % per0
                  let off1 := (f0 + per0 * (p1 / per0 + 1) - p1) % per0
                  let q1 := p1 + off1
                  let p2 := p0 + ((info0.run.r - (p0 + Pext.length)) / per0) * per0
                  let last0 := f0 + ((info0.run.r - f0) / per0 - 1) * per0
                  let q2 := if last0 + per0 ≤ p2 + Pext.length then last0 else last0 - per0
                  match runAnchored S A ⟨p1, q1, p1 + Pext.length, t, t', none⟩ with
                  | some j => some j
                  | none => runAnchored S A ⟨p2, q2, p2 + Pext.length, t, t', none⟩
                else none)
        else none := by
  dsimp only [extendedIPMQuery]
  rw [ite_eq_left hfit, dite_eq_right hT]

end ExtendedIPMDataStructure

end Papers.arxiv_2404_17502

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Kazushi Taketsugu, Yuto
   Nakashima, Shunsuke Inenaga, Hideo Bannai, Jakub Radoszewski, "Tight bounds on the number of
   non-equivalent parameterized squares in a word", arXiv:2408.04920,
   https://arxiv.org/abs/2408.04920. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04920.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Sign

/-!
# Parameterized Periodicity Lemmas and Alphabet-Coverage Bounds

Formalizes all periodicity and permutation lemmas of `arXiv:2408.04920`
(`main.tex`, Sections 2.3 and 3):

- **Lemma 1** (`lem:prev-p-perlem1`, Lemma 3 of Apostolico–Giancarlo 2008):
  `gcd_isPPeriod_of_comm`.
- **Lemma 2** (`lem:prev-p-perlem2`, Lemma 5 of Ideguchi et al. 2023):
  `gcd_isPPeriod_of_ideguchi_bound`.
- **Lemma 3** (`lem:prev-p-per2`, Lemma 4 of Ideguchi et al. 2023):
  `substr_alphabet_card_ge_of_minPPeriod`.
- **Lemma 4** (`lem:substr-character-occ`): `substr_alphabet_card_ge`.
- **Corollary 1** (`coro:substr-character-occ`): `substr_alphabet_card_ge_pred`.
- **Lemma 5** (`lem:permutation`): `perm_commute_of_agree_on_card_sub_two`.
- **Lemma 6** (`lem:p-perlem`): `gcd_isPPeriod`.
- **Lemma 7** (`lem:overlapping-period`): `overlapping_isPPeriod`,
  `overlapping_isPPeriod_of_isInfix`.
- **Lemma 8** (`lem:period-extension`): `period_extension`, `period_extension_of_full_alphabet`,
  `period_extension_exists`, and `period_extension_counterexample_ambient`.
-/

public section

namespace Papers.arxiv_2408_04920

section CommutingPeriodicity

variable {α : Type*}

private theorem isPPeriodBy_sub_of_comm {s : List α} {p q : ℕ} {f g : Equiv.Perm α}
    (hp : IsPPeriodBy p f s) (hq : IsPPeriodBy q g s)
    (hlen : p + q ≤ s.length) (hcomm : f * g = g * f) (hqp : q < p) :
    IsPPeriodBy (p - q) (g⁻¹ * f) s := by
  rw [isPPeriodBy_iff_getElem]
  refine ⟨by omega, fun i hi ↦ ?_⟩
  by_cases hip : i + p < s.length
  · have h1 : f s[i] = s[i + p] := isPPeriodBy_getElem hp hip
    have h2 : g s[i + (p - q)] = s[i + (p - q) + q]'(by omega) :=
      isPPeriodBy_getElem hq (by omega)
    have h2' : g s[i + (p - q)] = s[i + p] := by
      convert h2 using 2
      omega
    rw [Equiv.Perm.mul_apply, h1, ← h2']
    exact g.symm_apply_apply _
  · have hqi : q ≤ i := by omega
    have hjp : (i - q) + p < s.length := by omega
    have hjq : (i - q) + q < s.length := by omega
    have h1 : f s[i - q] = s[(i - q) + p] := isPPeriodBy_getElem hp hjp
    have h2 : g s[i - q] = s[(i - q) + q] := isPPeriodBy_getElem hq hjq
    have h1' : f s[i - q] = s[i + (p - q)] := by
      convert h1 using 2
      omega
    have h2' : g s[i - q] = s[i] := by
      convert h2 using 2
      omega
    have hcomm_inv : g⁻¹ * f = f * g⁻¹ := by
      calc g⁻¹ * f = g⁻¹ * (f * g * g⁻¹) := by rw [mul_inv_cancel_right]
        _ = g⁻¹ * (g * f * g⁻¹) := by rw [hcomm]
        _ = (g⁻¹ * g) * (f * g⁻¹) := by rw [mul_assoc, mul_assoc]
        _ = f * g⁻¹ := by rw [inv_mul_cancel, one_mul]
    rw [hcomm_inv, Equiv.Perm.mul_apply, ← h2']
    have hinv : g⁻¹ (g s[i - q]) = s[i - q] := g.symm_apply_apply _
    rw [hinv, h1']

/-- **Lemma 1 (`lem:prev-p-perlem1`, Lemma 3 of Apostolico–Giancarlo 2008, `main.tex` L202–205):**
If $p \parallel_f s$, $q \parallel_g s$, $p + q \le |s|$, and $f \circ g = g \circ f$, then
$\gcd(p, q) \parallel s$. -/
theorem gcd_isPPeriod_of_comm {s : List α} {p q : ℕ} {f g : Equiv.Perm α}
    (hp : IsPPeriodBy p f s) (hq : IsPPeriodBy q g s)
    (hlen : p + q ≤ s.length) (hcomm : f * g = g * f) :
    IsPPeriod (Nat.gcd p q) s := by
  suffices h : ∀ n : ℕ, ∀ p q : ℕ, p + q = n →
      ∀ f g : Equiv.Perm α, IsPPeriodBy p f s → IsPPeriodBy q g s →
      p + q ≤ s.length → f * g = g * f → IsPPeriod (Nat.gcd p q) s from
    h (p + q) p q rfl f g hp hq hlen hcomm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hsum f g hp hq hlen hcomm
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have hsub := isPPeriodBy_sub_of_comm hq hp (by omega) hcomm.symm hpq
      have hcomm' : f * (f⁻¹ * g) = (f⁻¹ * g) * f := by
        calc f * (f⁻¹ * g) = g := mul_inv_cancel_left f g
          _ = f⁻¹ * (f * g) := (inv_mul_cancel_left f g).symm
          _ = f⁻¹ * (g * f) := by rw [hcomm]
          _ = (f⁻¹ * g) * f := (mul_assoc f⁻¹ g f).symm
      have hrec := ih (p + (q - p)) (by have := hp.pos; omega) p (q - p) rfl f (f⁻¹ * g)
        hp hsub (by omega) hcomm'
      simpa only [Nat.gcd_sub_self_right (le_of_lt hpq)] using hrec
    · simpa only [Nat.gcd_self] using (IsPPeriod.of_by hp)
    · have hsub := isPPeriodBy_sub_of_comm hp hq hlen hcomm hqp
      have hcomm' : (g⁻¹ * f) * g = g * (g⁻¹ * f) := by
        calc (g⁻¹ * f) * g = g⁻¹ * (f * g) := mul_assoc g⁻¹ f g
          _ = g⁻¹ * (g * f) := by rw [hcomm]
          _ = f := inv_mul_cancel_left g f
          _ = g * (g⁻¹ * f) := (mul_inv_cancel_left g f).symm
      have hrec := ih ((p - q) + q) (by have := hq.pos; omega) (p - q) q rfl (g⁻¹ * f) g
        hsub hq (by omega) hcomm'
      simpa only [Nat.gcd_sub_self_left (le_of_lt hqp)] using hrec

end CommutingPeriodicity

private theorem perm_pow_mem_finset {α : Type*} {f : Equiv.Perm α} {U : Finset α}
    (hinv : ∀ a : α, a ∈ U ↔ f a ∈ U) (d : ℕ) : ∀ a : α, a ∈ U ↔ (f ^ d) a ∈ U := by
  induction d with
  | zero => intro a; simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
  | succ d ih =>
    intro a
    rw [pow_succ', Equiv.Perm.mul_apply, ← hinv, ih]

section AlphabetCoverage

variable {α : Type*} [DecidableEq α]

private theorem perm_mapsTo_finset_iff {f : Equiv.Perm α} {U : Finset α}
    (hsub : U.image f ⊆ U) : ∀ a : α, a ∈ U ↔ f a ∈ U := by
  have heq : U.image f = U :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective U f.injective])
  intro a
  constructor
  · intro ha
    rw [← heq]
    exact Finset.mem_image_of_mem f ha
  · intro hfa
    rw [← heq] at hfa
    rcases Finset.mem_image.mp hfa with ⟨b, hb, hfb⟩
    exact f.injective hfb ▸ hb

/-- **Lemma 4 (`lem:substr-character-occ`, `main.tex` L250–255):**
If $p \parallel s$, $s'$ is a substring of $s$, $2 \le k \le |\Sigma_s| + 1$, and
$|s'| \ge p (k - 2) + 1$, then $|\Sigma_{s'}| \ge k - 1$. -/
theorem substr_alphabet_card_ge {s s' : List α} {p k : ℕ}
    (hp : IsPPeriod p s) (hsub : s' <:+: s)
    (hk_lo : 2 ≤ k) (hk_hi : k ≤ (alphabet s).card + 1)
    (hlen : p * (k - 2) + 1 ≤ s'.length) :
    k - 1 ≤ (alphabet s').card := by
  induction k generalizing s' with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      have hne : s' ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hlen
        omega
      have hpos : 0 < (alphabet s').card := alphabet_card_pos_iff.mpr hne
      omega
    · have hm_lo : 2 ≤ m := by omega
      have hm_hi : m ≤ (alphabet s).card := by omega
      have hpos_p : 0 < p := hp.pos
      have hlen_m : p * (m - 2) + 1 ≤ s'.length := by
        have h1 : m - 2 ≤ m + 1 - 2 := by omega
        have h2 : p * (m - 2) ≤ p * (m + 1 - 2) := Nat.mul_le_mul_left p h1
        omega
      have hge_prev : m - 1 ≤ (alphabet s').card :=
        ih hsub hm_lo (by omega) hlen_m
      by_contra hlt
      have hcard_s' : (alphabet s').card = m - 1 := by omega
      let i : ℕ := p * (m - 2) + 1
      have hip_le : i + p ≤ s'.length := by
        have : p * (m + 1 - 2) = p * (m - 2) + p := by
          have : m + 1 - 2 = (m - 2) + 1 := by omega
          rw [this, mul_add, mul_one]
        omega
      let u : List α := s'.take i
      let v : List α := (s'.drop p).take i
      have hu_sub : u <:+: s := (List.take_prefix i s').isInfix.trans hsub
      have hu_len : u.length = i := List.length_take_of_le (by omega)
      have hu_card_ge : m - 1 ≤ (alphabet u).card :=
        ih hu_sub hm_lo (by omega) (by rw [hu_len])
      have hu_sub_s' : alphabet u ⊆ alphabet s' :=
        alphabet_subset_of_isInfix (List.take_prefix i s').isInfix
      have hu_eq_s' : alphabet u = alphabet s' :=
        Finset.eq_of_subset_of_card_le hu_sub_s' (by omega)
      rcases hp.exists_by with ⟨f, hf⟩
      have hf' : IsPPeriodBy p f s' := isPPeriodBy_of_isInfix hf hsub
      have hmap : u.map f = v := by
        apply List.ext_getElem
        · simp only [u, v, List.length_map, List.length_take, List.length_drop]
          omega
        · intro j hj₁ hj₂
          simp only [u, v, List.getElem_map, List.getElem_take, List.getElem_drop]
          have hjp : j + p < s'.length := by
            simp only [u, List.length_map, List.length_take] at hj₁
            omega
          simpa only [Nat.add_comm] using isPPeriodBy_getElem hf' hjp
      have himg_sub : (alphabet u).image f ⊆ alphabet u := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
        rw [mem_alphabet_iff] at ha
        have hmem_v : f a ∈ v := hmap ▸ List.mem_map_of_mem ha
        have hmem_s' : f a ∈ s' := (drop_take_isInfix s' p i).subset hmem_v
        rw [hu_eq_s', mem_alphabet_iff]
        exact hmem_s'
      have hinv : ∀ a : α, a ∈ alphabet u ↔ f a ∈ alphabet u := perm_mapsTo_finset_iff himg_sub
      rcases hsub with ⟨pref, suff, hs_eq⟩
      have hall : alphabet s ⊆ alphabet u := by
        intro c hc
        rw [mem_alphabet_iff] at hc
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
        have hp_lt_s' : p < s'.length := by omega
        by_cases hle : pref.length ≤ t
        · let d : ℕ := (t - pref.length) / p
          let rem : ℕ := (t - pref.length) % p
          have hrem_lt : rem < p := Nat.mod_lt _ hpos_p
          let r : ℕ := pref.length + rem
          have hr_dp : r + d * p = t := by
            have hdiv := Nat.div_add_mod (t - pref.length) p
            have : d * p + rem = t - pref.length := by
              rw [mul_comm]
              exact hdiv
            omega
          have hsr_mem : s[r]'(by omega) ∈ alphabet u := by
            rw [hu_eq_s', mem_alphabet_iff]
            have hr_eq : s[r]'(by omega) = s'[rem]'(by omega) := by
              subst hs_eq
              have ha : (pref ++ s' ++ suff)[r]'(by omega) =
                  (pref ++ (s' ++ suff))[r]'(by simp only [List.length_append] at ht ⊢; omega) := by
                simp only [List.append_assoc]
              rw [ha, List.getElem_append_right (Nat.le_add_right _ _)]
              simp only [Nat.add_sub_cancel_left]
              rw [List.getElem_append_left (by omega)]
            rw [hr_eq]
            exact List.getElem_mem _
          have hiter := isPPeriodBy_iterate_getElem hf (i := r) (r := d) (by omega)
          have hst_eq : s[t] = (f ^ d) (s[r]'(by omega)) := by
            convert hiter.symm using 2
            exact hr_dp.symm
          rw [hst_eq]
          exact (perm_pow_mem_finset hinv d _).mp hsr_mem
        · let d : ℕ := (pref.length - t + p - 1) / p
          have hdp_lo : pref.length - t ≤ d * p := by
            have hdiv := Nat.div_add_mod (pref.length - t + p - 1) p
            have hmod := Nat.mod_lt (pref.length - t + p - 1) hpos_p
            have : d * p + (pref.length - t + p - 1) % p = pref.length - t + p - 1 := by
              rw [mul_comm]
              exact hdiv
            omega
          have hdp_hi : d * p < pref.length - t + p := by
            have : d * p ≤ pref.length - t + p - 1 := Nat.div_mul_le_self _ p
            omega
          let r : ℕ := t + d * p
          have hr_lo : pref.length ≤ r := by omega
          have hr_hi : r < pref.length + s'.length := by omega
          have hr_lt_s : r < s.length := by
            rw [← hs_eq, List.length_append, List.length_append]
            omega
          have hsr_mem : s[r]'hr_lt_s ∈ alphabet u := by
            rw [hu_eq_s', mem_alphabet_iff]
            have hr_eq : s[r]'hr_lt_s = s'[r - pref.length]'(by omega) := by
              subst hs_eq
              have ha : (pref ++ s' ++ suff)[r]'hr_lt_s =
                  (pref ++ (s' ++ suff))[r]'(by
                    simp only [List.length_append] at hr_lt_s ⊢; omega) := by
                simp only [List.append_assoc]
              rw [ha, List.getElem_append_right hr_lo]
              rw [List.getElem_append_left (by omega)]
            rw [hr_eq]
            exact List.getElem_mem _
          have hiter := isPPeriodBy_iterate_getElem hf (i := t) (r := d) hr_lt_s
          exact (perm_pow_mem_finset hinv d s[t]).mpr (hiter ▸ hsr_mem)
      have hcard_le : (alphabet s).card ≤ (alphabet u).card := Finset.card_le_card hall
      rw [hu_eq_s', hcard_s'] at hcard_le
      omega

/-- **Corollary 1 (`coro:substr-character-occ`, `main.tex` L282–287):**
If $p \parallel s$ and $s'$ is a substring of $s$ with $|s'| \ge p (|\Sigma_s| - 2) + 1$, then
$|\Sigma_{s'}| \ge |\Sigma_s| - 1$. -/
theorem substr_alphabet_card_ge_pred {s s' : List α} {p : ℕ}
    (hp : IsPPeriod p s) (hsub : s' <:+: s)
    (hlen : p * ((alphabet s).card - 2) + 1 ≤ s'.length) :
    (alphabet s).card - 1 ≤ (alphabet s').card := by
  by_cases h2 : 2 ≤ (alphabet s).card
  · exact substr_alphabet_card_ge hp hsub h2 (Nat.le_succ _) hlen
  · omega

/-- **Lemma 3 (`lem:prev-p-per2`, Lemma 4 of Ideguchi et al. 2023, `main.tex` L219–224):**
For any substring $s'$ of $s$, if $|s'| \ge \mathrm{p}(s) \cdot (|\Sigma_s| - 1)$, then
$|\Sigma_{s'}| \ge |\Sigma_s| - 1$. -/
theorem substr_alphabet_card_ge_of_minPPeriod {s s' : List α}
    (hsub : s' <:+: s)
    (hlen : minPPeriod s * ((alphabet s).card - 1) ≤ s'.length) :
    (alphabet s).card - 1 ≤ (alphabet s').card := by
  by_cases h2 : 2 ≤ (alphabet s).card
  · have hpos := minPPeriod_pos s
    have hmul : minPPeriod s * ((alphabet s).card - 2) + 1 ≤
        minPPeriod s * ((alphabet s).card - 1) := by
      have : (alphabet s).card - 1 = ((alphabet s).card - 2) + 1 := by omega
      rw [this, mul_add, mul_one]
      omega
    exact substr_alphabet_card_ge_pred (isPPeriod_minPPeriod s) hsub (le_trans hmul hlen)
  · omega

end AlphabetCoverage

section PermutationCommutativity

/-- Auxiliary: two permutations of a finite type that agree on a subset of size at least
$|\Sigma| - 2$ commute. -/
private theorem perm_commute_of_agree_on_card_ge_sub_two {α : Type*} [Fintype α]
    {S : Finset α} (hS : Fintype.card α - 2 ≤ S.card)
    {f g : Equiv.Perm α} (hagree : ∀ a ∈ S, f (g a) = g (f a)) :
    f * g = g * f := by
  classical
  let k : Equiv.Perm α := (f * g)⁻¹ * (g * f)
  have hk_fix : ∀ a ∈ S, k a = a := by
    intro a ha
    change ((f * g)⁻¹ * (g * f)) a = a
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    exact (hagree a ha).symm
  by_contra hne
  have hk_ne_one : k ≠ 1 := by
    intro hk1
    apply hne
    have h1 : (f * g) * k = f * g := by rw [hk1, mul_one]
    have h2 : (f * g) * k = g * f := by simp only [k, mul_inv_cancel_left]
    exact h1.symm.trans h2
  have hex : ∃ u : α, k u ≠ u := by
    by_contra hall
    push Not at hall
    exact hk_ne_one (Equiv.ext hall)
  rcases hex with ⟨u, hu⟩
  let T : Finset α := Finset.univ \ S
  have hT_card : T.card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    omega
  have huT : u ∈ T := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ u, fun h ↦ hu (hk_fix u h)⟩
  have hku_ne : k (k u) ≠ k u := fun h ↦ hu (k.injective h)
  have hkuT : k u ∈ T := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, fun h ↦ hku_ne (hk_fix (k u) h)⟩
  have hpair_sub : ({u, k u} : Finset α) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact huT
    · exact (Finset.mem_singleton.mp hx') ▸ hkuT
  have hpair_card : ({u, k u} : Finset α).card = 2 := Finset.card_pair hu.symm
  have hT_eq : ({u, k u} : Finset α) = T :=
    Finset.eq_of_subset_of_card_le hpair_sub (by omega)
  have hkku_T : k (k u) ∈ T := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, fun h ↦ hku_ne (by
      have := hk_fix (k (k u)) h
      exact k.injective this)⟩
  have hkku_eq : k (k u) = u := by
    rw [← hT_eq, Finset.mem_insert, Finset.mem_singleton] at hkku_T
    rcases hkku_T with h1 | h2
    · exact h1
    · exact absurd h2 hku_ne
  have hk_swap : k = Equiv.swap u (k u) := by
    ext x
    by_cases hx1 : x = u
    · subst hx1
      rw [Equiv.swap_apply_left]
    · by_cases hx2 : x = k u
      · subst hx2
        rw [Equiv.swap_apply_right, hkku_eq]
      · have hxS : x ∈ S := by
          by_contra hxnotS
          have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnotS⟩
          rw [← hT_eq, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with h | h
          · exact hx1 h
          · exact hx2 h
        rw [hk_fix x hxS, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hsign_swap : Equiv.Perm.sign k = -1 := by
    rw [hk_swap]
    exact Equiv.Perm.sign_swap hu.symm
  have hsign_one : Equiv.Perm.sign k = 1 := by
    simp only [k, map_mul, map_inv]
    rw [mul_comm (Equiv.Perm.sign g) (Equiv.Perm.sign f), inv_mul_cancel]
  rw [hsign_one] at hsign_swap
  exact absurd hsign_swap (by decide)

/-- **Lemma 5 (`lem:permutation`, `main.tex` L292–298):**
Assume $|\Sigma| \ge 2$ and $\Sigma' \subseteq \Sigma$ satisfies $|\Sigma'| = |\Sigma| - 2$
(equivalently $|\Sigma'| + 2 = |\Sigma|$). For any permutations $f, g$ of $\Sigma$, if
$(f \circ g)(a) = (g \circ f)(a)$ for all $a \in \Sigma'$, then $f$ and $g$ commute. -/
theorem perm_commute_of_agree_on_card_sub_two {α : Type*} [Fintype α]
    {S : Finset α} (hS : S.card + 2 = Fintype.card α)
    {f g : Equiv.Perm α} (hagree : ∀ a ∈ S, f (g a) = g (f a)) :
    f * g = g * f :=
  perm_commute_of_agree_on_card_ge_sub_two (by omega) hagree

/-- Auxiliary: if two permutations `f, g` preserve a finite set `A` and agree on a subset
`U ⊆ A` with $|U| \ge |A| - 1$, then they agree on all of `A`. -/
private theorem perm_eq_on_finset_of_card_sub_one {α : Type*}
    {A U : Finset α} (hUA : U ⊆ A) (hcard : A.card - 1 ≤ U.card)
    {f g : Equiv.Perm α}
    (hf : ∀ a ∈ A, f a ∈ A) (hg : ∀ a ∈ A, g a ∈ A)
    (hagree : ∀ a ∈ U, f a = g a) :
    ∀ a ∈ A, f a = g a := by
  classical
  intro a ha
  by_cases haU : a ∈ U
  · exact hagree a haU
  · have hU_eq : U = A.erase a := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxa ↦ haU (hxa ▸ hx), hUA hx⟩
      · rw [Finset.card_erase_of_mem ha]
        exact hcard
    have himg_eq : U.image f = U.image g := Finset.image_congr hagree
    have hf_sub : A.image f = A :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩; exact hf b hb)
        (by rw [Finset.card_image_of_injective A f.injective])
    have hg_sub : A.image g = A :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩; exact hg b hb)
        (by rw [Finset.card_image_of_injective A g.injective])
    have hdiff_f : A \ U.image f = {f a} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hxA, hxnot⟩
        rw [← hf_sub, Finset.mem_image] at hxA
        rcases hxA with ⟨b, hbA, rfl⟩
        by_contra hne
        have hbU : b ∈ U := by
          rw [hU_eq]
          exact Finset.mem_erase.mpr ⟨fun hba ↦ hne (congrArg f hba), hbA⟩
        exact hxnot (Finset.mem_image_of_mem f hbU)
      · rintro rfl
        refine ⟨hf a ha, fun hmem ↦ ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨b, hbU, hfb⟩
        exact haU (f.injective hfb ▸ hbU)
    have hdiff_g : A \ U.image g = {g a} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hxA, hxnot⟩
        rw [← hg_sub, Finset.mem_image] at hxA
        rcases hxA with ⟨b, hbA, rfl⟩
        by_contra hne
        have hbU : b ∈ U := by
          rw [hU_eq]
          exact Finset.mem_erase.mpr ⟨fun hba ↦ hne (congrArg g hba), hbA⟩
        exact hxnot (Finset.mem_image_of_mem g hbU)
      · rintro rfl
        refine ⟨hg a ha, fun hmem ↦ ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨b, hbU, hgb⟩
        exact haU (g.injective hgb ▸ hbU)
    have hsing : ({f a} : Finset α) = {g a} := by
      rw [← hdiff_f, ← hdiff_g, himg_eq]
    exact Finset.singleton_injective hsing

end PermutationCommutativity

section TighterPeriodicity

variable {α : Type*} [DecidableEq α]

/-- **Lemma 6 (`lem:p-perlem`, `main.tex` L312–315):**
Let $s$ be a string satisfying $p \parallel s$, $q \parallel s$, and $|\Sigma_s| \ge 2$.
If $p + q + \min(p, q) \cdot (|\Sigma_s| - 2) \le |s|$, then $\gcd(p, q) \parallel s$. -/
theorem gcd_isPPeriod {s : List α} {p q : ℕ}
    (hp : IsPPeriod p s) (hq : IsPPeriod q s)
    (hσ : 2 ≤ (alphabet s).card)
    (hlen : p + q + min p q * ((alphabet s).card - 2) ≤ s.length) :
    IsPPeriod (Nat.gcd p q) s := by
  obtain ⟨f, hf, hf_maps, hf_fix⟩ := exists_isPPeriodBy_mapsTo_alphabet hp
  obtain ⟨g, hg, hg_maps, hg_fix⟩ := exists_isPPeriodBy_mapsTo_alphabet hq
  set A : Finset α := alphabet s with hA_def
  set m : ℕ := min p q
  let s' : List α := s.take (m * (A.card - 2))
  have hs'_len : s'.length = m * (A.card - 2) := List.length_take_of_le (by omega)
  have hagree : ∀ a ∈ alphabet s', f (g a) = g (f a) := by
    intro a ha
    rw [mem_alphabet_iff] at ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have his : i < s.length := by
      rw [hs'_len] at hi
      omega
    have hs'_eq : s'[i] = s[i] := List.getElem_take
    rw [hs'_eq]
    have hipq : i + p + q < s.length := by
      rw [hs'_len] at hi
      omega
    have h1 : g (f s[i]) = s[i + p + q] := by
      rw [isPPeriodBy_getElem hf (by omega), isPPeriodBy_getElem hg hipq]
    have h2 : f (g s[i]) = s[i + q + p] := by
      rw [isPPeriodBy_getElem hg (by omega), isPPeriodBy_getElem hf (by omega)]
    rw [h1, h2]
    congr 1
    omega
  have hs'_card : A.card - 2 ≤ (alphabet s').card := by
    by_cases h3 : 3 ≤ A.card
    · have hm_per : IsPPeriod m s := by
        dsimp only [m]
        rcases le_total p q with hle | hle
        · rw [min_eq_left hle]; exact hp
        · rw [min_eq_right hle]; exact hq
      have hm_pos : 0 < m := hm_per.pos
      have hlen' : m * (A.card - 1 - 2) + 1 ≤ s'.length := by
        rw [hs'_len]
        have : A.card - 2 = (A.card - 1 - 2) + 1 := by omega
        rw [this, mul_add, mul_one]
        omega
      have hres := substr_alphabet_card_ge hm_per (List.take_prefix _ s).isInfix
        (k := A.card - 1) (by omega) (by rw [← hA_def]; omega) hlen'
      omega
    · omega
  have hf_iff : ∀ a, f a ∈ A ↔ a ∈ A := by
    intro a
    exact (perm_mapsTo_finset_iff (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact hf_maps b hb) a).symm
  have hg_iff : ∀ a, g a ∈ A ↔ a ∈ A := by
    intro a
    exact (perm_mapsTo_finset_iff (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact hg_maps b hb) a).symm
  let fA : Equiv.Perm {a : α // a ∈ A} := f.subtypePerm (fun a ↦ hf_iff a)
  let gA : Equiv.Perm {a : α // a ∈ A} := g.subtypePerm (fun a ↦ hg_iff a)
  have hsubA : alphabet s' ⊆ A := alphabet_subset_of_isInfix (List.take_prefix _ s).isInfix
  let embA : {a : α // a ∈ alphabet s'} ↪ {a : α // a ∈ A} :=
    ⟨fun x ↦ ⟨x.1, hsubA x.2⟩,
      fun x y h ↦ Subtype.ext (congrArg (fun z : {a : α // a ∈ A} ↦ z.1) h)⟩
  let SA : Finset {a : α // a ∈ A} := (alphabet s').attach.map embA
  have hSA_card : Fintype.card {a : α // a ∈ A} - 2 ≤ SA.card := by
    rw [Fintype.card_coe, Finset.card_map, Finset.card_attach]
    exact hs'_card
  have hcommA : fA * gA = gA * fA := by
    apply perm_commute_of_agree_on_card_ge_sub_two hSA_card
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨b, _, rfl⟩
    apply Subtype.ext
    exact hagree b.1 b.2
  have hcomm : f * g = g * f := by
    ext a
    by_cases ha : a ∈ A
    · have h := congrArg (fun (e : Equiv.Perm {x : α // x ∈ A}) ↦ (e ⟨a, ha⟩).1) hcommA
      exact h
    · simp only [Equiv.Perm.mul_apply, hf_fix a ha, hg_fix a ha]
  exact gcd_isPPeriod_of_comm hf hg (by omega) hcomm

/-- **Lemma 2 (`lem:prev-p-perlem2`, Lemma 5 of Ideguchi et al. 2023, `main.tex` L210–213):**
If $p \parallel s$, $q \parallel s$, and $p + q + \min(p, q) \cdot (|\Sigma_s| - 1) \le |s|$, then
$\gcd(p, q) \parallel s$. -/
theorem gcd_isPPeriod_of_ideguchi_bound {s : List α} {p q : ℕ}
    (hp : IsPPeriod p s) (hq : IsPPeriod q s)
    (hlen : p + q + min p q * ((alphabet s).card - 1) ≤ s.length) :
    IsPPeriod (Nat.gcd p q) s := by
  by_cases h2 : 2 ≤ (alphabet s).card
  · have hle : min p q * ((alphabet s).card - 2) ≤ min p q * ((alphabet s).card - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    exact gcd_isPPeriod hp hq h2 (by omega)
  · exact IsPPeriod.of_by (isPPeriodBy_one_of_alphabet_card_le_one (by omega)
      (Nat.gcd_pos_of_pos_left q hp.pos))

end TighterPeriodicity

section OverlappingAndExtension

variable {α : Type*} [DecidableEq α]

/-- **Lemma 7 (`lem:overlapping-period`, `main.tex` L333–337):**
For any strings $x, y, z$, if $p \parallel xy$, $p \parallel yz$, and
$|y| \ge p \cdot (|\Sigma_{xyz}| - 1) + 1$, then $p \parallel xyz$. -/
theorem overlapping_isPPeriod {x y z : List α} {p : ℕ}
    (hxy : IsPPeriod p (x ++ y)) (hyz : IsPPeriod p (y ++ z))
    (hlen : p * ((alphabet (x ++ y ++ z)).card - 1) + 1 ≤ y.length) :
    IsPPeriod p (x ++ y ++ z) := by
  have hy : y ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  set A : Finset α := alphabet (x ++ y ++ z) with hA_def
  have hpos_p : 0 < p := hxy.pos
  by_cases hA2 : 2 ≤ A.card
  · rcases hxy.exists_by with ⟨f₀, hf₀⟩
    rcases hyz.exists_by with ⟨g₀, hg₀⟩
    have hf₀_maps : ∀ a ∈ alphabet ((x ++ y).take ((x ++ y).length - p)), f₀ a ∈ A := by
      intro a ha
      rw [mem_alphabet_iff] at ha
      have hmem : f₀ a ∈ ((x ++ y).take ((x ++ y).length - p)).map f₀ := List.mem_map_of_mem ha
      rw [hf₀.map_take_eq_drop] at hmem
      have h1 : f₀ a ∈ x ++ y := (List.drop_suffix p (x ++ y)).isInfix.subset hmem
      exact alphabet_subset_of_isInfix (List.prefix_append (x ++ y) z).isInfix
        (mem_alphabet_iff.mpr h1)
    have hg₀_maps : ∀ a ∈ alphabet ((y ++ z).take ((y ++ z).length - p)), g₀ a ∈ A := by
      intro a ha
      rw [mem_alphabet_iff] at ha
      have hmem : g₀ a ∈ ((y ++ z).take ((y ++ z).length - p)).map g₀ := List.mem_map_of_mem ha
      rw [hg₀.map_take_eq_drop] at hmem
      have h1 : g₀ a ∈ y ++ z := (List.drop_suffix p (y ++ z)).isInfix.subset hmem
      have hyz_sub : y ++ z <:+: x ++ y ++ z := by
        rw [List.append_assoc]
        exact (List.suffix_append x (y ++ z)).isInfix
      exact alphabet_subset_of_isInfix hyz_sub (mem_alphabet_iff.mpr h1)
    have hUxy_sub : alphabet ((x ++ y).take ((x ++ y).length - p)) ⊆ A :=
      alphabet_subset_of_isInfix
        ((List.take_prefix _ (x ++ y)).isInfix.trans (List.prefix_append (x ++ y) z).isInfix)
    have hUyz_sub : alphabet ((y ++ z).take ((y ++ z).length - p)) ⊆ A := by
      have hyz_sub : y ++ z <:+: x ++ y ++ z := by
        rw [List.append_assoc]
        exact (List.suffix_append x (y ++ z)).isInfix
      exact alphabet_subset_of_isInfix ((List.take_prefix _ (y ++ z)).isInfix.trans hyz_sub)
    obtain ⟨f, hf_agree, hf_maps, _⟩ :=
      exists_perm_agree_mapsTo_finset f₀ _ A hUxy_sub hf₀_maps
    obtain ⟨g, hg_agree, hg_maps, _⟩ :=
      exists_perm_agree_mapsTo_finset g₀ _ A hUyz_sub hg₀_maps
    have hf : IsPPeriodBy p f (x ++ y) := by
      refine IsPPeriodBy.mk hf₀.pos ?_
      rw [← hf₀.map_take_eq_drop]
      exact List.map_congr_left fun a ha ↦ hf_agree a (mem_alphabet_iff.mpr ha)
    have hg : IsPPeriodBy p g (y ++ z) := by
      refine IsPPeriodBy.mk hg₀.pos ?_
      rw [← hg₀.map_take_eq_drop]
      exact List.map_congr_left fun a ha ↦ hg_agree a (mem_alphabet_iff.mpr ha)
    have hfy : IsPPeriodBy p f y := isPPeriodBy_of_isInfix hf (List.suffix_append x y).isInfix
    have hgy : IsPPeriodBy p g y := isPPeriodBy_of_isInfix hg (List.prefix_append y z).isInfix
    let u : List α := y.take (y.length - p)
    have hy_gt_p : p + 1 ≤ y.length := by
      have : p * 1 + 1 ≤ p * (A.card - 1) + 1 := by
        have := Nat.mul_le_mul_left p (show 1 ≤ A.card - 1 by omega)
        omega
      omega
    have hu_len : u.length = y.length - p := List.length_take_of_le (Nat.sub_le _ _)
    have hu_ge : p * (A.card - 2) + 1 ≤ u.length := by
      rw [hu_len]
      have : p * (A.card - 1) = p * (A.card - 2) + p := by
        have : A.card - 1 = (A.card - 2) + 1 := by omega
        rw [this, mul_add, mul_one]
      omega
    have hfg_u : ∀ a ∈ alphabet u, f a = g a := by
      intro a ha
      rw [mem_alphabet_iff] at ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hiu : i < y.length - p := by simpa only [hu_len] using hi
      have heq_u : u[i] = y[i] := List.getElem_take
      rw [heq_u, isPPeriodBy_getElem hfy (by omega), isPPeriodBy_getElem hgy (by omega)]
    have hu_sub_xy : u <:+: x ++ y :=
      (List.take_prefix _ y).isInfix.trans (List.suffix_append x y).isInfix
    have hu_sub_yz : u <:+: y ++ z :=
      (List.take_prefix _ y).isInfix.trans (List.prefix_append y z).isInfix
    have hu_sub_A : alphabet u ⊆ A :=
      alphabet_subset_of_isInfix (hu_sub_xy.trans (List.prefix_append (x ++ y) z).isInfix)
    have hfg_A : ∀ a ∈ A, f a = g a := by
      have hxy_le : (alphabet (x ++ y)).card ≤ A.card :=
        alphabet_card_le_of_isInfix (List.prefix_append (x ++ y) z).isInfix
      have hyz_le : (alphabet (y ++ z)).card ≤ A.card := by
        have hyz_sub : y ++ z <:+: x ++ y ++ z := by
          rw [List.append_assoc]
          exact (List.suffix_append x (y ++ z)).isInfix
        exact alphabet_card_le_of_isInfix hyz_sub
      by_cases hxy_eq : (alphabet (x ++ y)).card = A.card
      · have hu_card : A.card - 1 ≤ (alphabet u).card := by
          have := substr_alphabet_card_ge_pred (IsPPeriod.of_by hf) hu_sub_xy
            (by rw [hxy_eq]; exact hu_ge)
          simpa only [hxy_eq] using this
        exact perm_eq_on_finset_of_card_sub_one hu_sub_A hu_card hf_maps hg_maps hfg_u
      · by_cases hyz_eq : (alphabet (y ++ z)).card = A.card
        · have hu_card : A.card - 1 ≤ (alphabet u).card := by
            have := substr_alphabet_card_ge_pred (IsPPeriod.of_by hg) hu_sub_yz
              (by rw [hyz_eq]; exact hu_ge)
            simpa only [hyz_eq] using this
          exact perm_eq_on_finset_of_card_sub_one hu_sub_A hu_card hf_maps hg_maps hfg_u
        · have hxy_pos : 1 ≤ (alphabet (x ++ y)).card := by
            have : 0 < (alphabet y).card := alphabet_card_pos_iff.mpr hy
            have := alphabet_card_le_of_isInfix (List.suffix_append x y).isInfix
            omega
          have hyz_pos : 1 ≤ (alphabet (y ++ z)).card := by
            have : 0 < (alphabet y).card := alphabet_card_pos_iff.mpr hy
            have := alphabet_card_le_of_isInfix (List.prefix_append y z).isInfix
            omega
          have hu_ge_xy : (alphabet (x ++ y)).card ≤ (alphabet u).card := by
            have h1 : (alphabet (x ++ y)).card + 1 - 2 ≤ A.card - 2 := by omega
            have h2 := Nat.mul_le_mul_left p h1
            have hres := substr_alphabet_card_ge (IsPPeriod.of_by hf) hu_sub_xy
              (k := (alphabet (x ++ y)).card + 1) (by omega) (le_refl _) (by omega)
            omega
          have hu_ge_yz : (alphabet (y ++ z)).card ≤ (alphabet u).card := by
            have h1 : (alphabet (y ++ z)).card + 1 - 2 ≤ A.card - 2 := by omega
            have h2 := Nat.mul_le_mul_left p h1
            have hres := substr_alphabet_card_ge (IsPPeriod.of_by hg) hu_sub_yz
              (k := (alphabet (y ++ z)).card + 1) (by omega) (le_refl _) (by omega)
            omega
          have hu_eq_xy : alphabet u = alphabet (x ++ y) :=
            Finset.eq_of_subset_of_card_le (alphabet_subset_of_isInfix hu_sub_xy) hu_ge_xy
          have hu_eq_yz : alphabet u = alphabet (y ++ z) :=
            Finset.eq_of_subset_of_card_le (alphabet_subset_of_isInfix hu_sub_yz) hu_ge_yz
          have hA_eq_u : A = alphabet u := by
            ext c
            simp only [A, alphabet_append, Finset.mem_union]
            constructor
            · rintro ((hc | hc) | hc)
              · rw [hu_eq_xy, alphabet_append]; exact Finset.mem_union_left _ hc
              · rw [hu_eq_xy, alphabet_append]; exact Finset.mem_union_right _ hc
              · rw [hu_eq_yz, alphabet_append]; exact Finset.mem_union_right _ hc
            · intro hc
              simpa only [A, alphabet_append, Finset.mem_union] using hu_sub_A hc
          intro a ha
          exact hfg_u a (hA_eq_u ▸ ha)
    apply IsPPeriod.of_by (f := f)
    rw [isPPeriodBy_iff_getElem]
    refine ⟨hpos_p, fun i hi ↦ ?_⟩
    by_cases hleft : i + p < (x ++ y).length
    · have h1 : (x ++ y ++ z)[i] = (x ++ y)[i] :=
        List.getElem_append_left (by omega)
      have h2 : (x ++ y ++ z)[i + p] = (x ++ y)[i + p] :=
        List.getElem_append_left hleft
      rw [h1, h2]
      exact isPPeriodBy_getElem hf hleft
    · have hx_le : x.length ≤ i := by
        simp only [List.length_append] at hleft
        omega
      have hyz_idx : (i - x.length) + p < (y ++ z).length := by
        simp only [List.length_append] at hi ⊢
        omega
      have h1 : (x ++ y ++ z)[i] = (y ++ z)[i - x.length] := by
        have ha : (x ++ y ++ z)[i] = (x ++ (y ++ z))[i]'(by
            simp only [List.length_append] at hi ⊢; omega) := by
          simp only [List.append_assoc]
        rw [ha, List.getElem_append_right hx_le]
      have h2 : (x ++ y ++ z)[i + p] = (y ++ z)[(i - x.length) + p] := by
        have ha : (x ++ y ++ z)[i + p] = (x ++ (y ++ z))[i + p]'(by
            simp only [List.length_append] at hi ⊢; omega) := by
          simp only [List.append_assoc]
        rw [ha, List.getElem_append_right (by omega)]
        congr 1
        omega
      have hmemA : (x ++ y ++ z)[i] ∈ A := mem_alphabet_iff.mpr (List.getElem_mem _)
      rw [hfg_A _ hmemA, h1, h2]
      exact isPPeriodBy_getElem hg hyz_idx
  · exact IsPPeriod.of_by
      (isPPeriodBy_one_of_alphabet_card_le_one (by rw [← hA_def]; omega) hpos_p)

/-- Variant of **Lemma 7 (`lem:overlapping-period`, `main.tex` L333–337)** parameterized by an
ambient superstring $s$ containing $xyz$, matching the $|\Sigma_s|$ notation in `main.tex` L335. -/
theorem overlapping_isPPeriod_of_isInfix {s x y z : List α} {p : ℕ}
    (hsub : x ++ y ++ z <:+: s)
    (hxy : IsPPeriod p (x ++ y)) (hyz : IsPPeriod p (y ++ z))
    (hlen : p * ((alphabet s).card - 1) + 1 ≤ y.length) :
    IsPPeriod p (x ++ y ++ z) := by
  have hle : (alphabet (x ++ y ++ z)).card ≤ (alphabet s).card :=
    alphabet_card_le_of_isInfix hsub
  have hmul : p * ((alphabet (x ++ y ++ z)).card - 1) + 1 ≤
      p * ((alphabet s).card - 1) + 1 := by
    have := Nat.mul_le_mul_left p (show (alphabet (x ++ y ++ z)).card - 1 ≤
      (alphabet s).card - 1 by omega)
    omega
  exact overlapping_isPPeriod hxy hyz (le_trans hmul hlen)

/-- **Lemma 8 (`lem:period-extension`, `main.tex` L354–358):**
Let $t$ satisfy $q \parallel_g t$, and let $s$ be a prefix of $t$ satisfying $p \parallel_f s$,
where $f$ and $g$ preserve the effective alphabet $\Sigma_t$ (automatic when $\Sigma = \Sigma_t$;
see `period_extension_counterexample_ambient` for why invariance on $\Sigma_t$ is needed when
$\Sigma_t \subsetneq \Sigma$). If $p (|\Sigma_t| - 2) + q + 1 \le |s|$ and $q = k p$, then
$p \parallel_f t$. -/
theorem period_extension {t s : List α} {p q k : ℕ} {f g : Equiv.Perm α}
    (ht : IsPPeriodBy q g t) (hpre : s <+: t) (hs : IsPPeriodBy p f s)
    (hf_inv : ∀ c ∈ alphabet t, f c ∈ alphabet t)
    (hg_inv : ∀ c ∈ alphabet t, g c ∈ alphabet t)
    (hlen : p * ((alphabet t).card - 2) + q + 1 ≤ s.length)
    (hdiv : q = k * p) :
    IsPPeriodBy p f t := by
  have hpos_p : 0 < p := hs.pos
  have hpos_q : 0 < q := ht.pos
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    omega
  by_cases hcard2 : 2 ≤ (alphabet t).card
  · set L : ℕ := p * ((alphabet t).card - 2) + 1
    set s' : List α := s.take L
    have hs'_len : s'.length = L := List.length_take_of_le (by omega)
    have hpre_get : ∀ i (hi : i < s.length), s[i] = t[i]'(lt_of_lt_of_le hi hpre.length_le) := by
      rcases hpre with ⟨suff, rfl⟩
      intro i hi
      exact (List.getElem_append_left hi).symm
    have hgf_s' : ∀ a ∈ alphabet s', g a = (f ^ k) a := by
      intro a ha
      rw [mem_alphabet_iff] at ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hiL : i < L := by simpa only [hs'_len] using hi
      have hs'_eq : s'[i] = s[i] := List.getElem_take
      rw [hs'_eq]
      have hiq_s : i + q < s.length := by omega
      have hiq_t : i + q < t.length := lt_of_lt_of_le hiq_s hpre.length_le
      have h1 : g s[i] = s[i + q] := by
        rw [hpre_get i (by omega), isPPeriodBy_getElem ht hiq_t, ← hpre_get (i + q) hiq_s]
      have h2 : (f ^ k) s[i] = s[i + q] := by
        have hiter := isPPeriodBy_iterate_getElem hs (i := i) (r := k) (by omega)
        convert hiter using 2
        omega
      rw [h1, h2]
    -- Show |Σ_{s'}| ≥ |Σ_t| - 1 by contradiction, following main.tex L367–370
    have hs'_card : (alphabet t).card - 1 ≤ (alphabet s').card := by
      by_contra hlt
      have hs'_le : (alphabet s').card ≤ (alphabet t).card - 2 := by omega
      have hs'_sub_s : alphabet s' ⊆ alphabet s :=
        alphabet_subset_of_isInfix (List.take_prefix L s).isInfix
      have hs_eq_s' : alphabet s = alphabet s' := by
        have hcard_ge : (alphabet s).card ≤ (alphabet s').card := by
          by_contra hgt
          have hk0_lo : 2 ≤ (alphabet s').card + 2 := by omega
          have hk0_hi : (alphabet s').card + 2 ≤ (alphabet s).card + 1 := by omega
          have hlen_k0 : p * ((alphabet s').card + 2 - 2) + 1 ≤ s'.length := by
            have hsub2 : (alphabet s').card + 2 - 2 = (alphabet s').card := by omega
            rw [hsub2, hs'_len]
            have : p * (alphabet s').card ≤ p * ((alphabet t).card - 2) :=
              Nat.mul_le_mul_left p hs'_le
            omega
          have hge := substr_alphabet_card_ge (IsPPeriod.of_by hs)
            (List.take_prefix L s).isInfix hk0_lo hk0_hi hlen_k0
          change (alphabet s').card + 2 - 1 ≤ (alphabet s').card at hge
          omega
        exact (Finset.eq_of_subset_of_card_le hs'_sub_s hcard_ge).symm
      -- Show f preserves alphabet s'
      have hf_s'_sub : (alphabet s').image f ⊆ alphabet s' := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
        rw [mem_alphabet_iff] at ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hiL : i < L := by simpa only [hs'_len] using hi
        have hs'_eq : s'[i] = s[i] := List.getElem_take
        rw [hs'_eq]
        have hip_s : i + p < s.length := by
          have : p ≤ q := by
            rw [hdiv]
            exact Nat.le_mul_of_pos_left p hk_pos
          omega
        rw [isPPeriodBy_getElem hs hip_s, ← hs_eq_s', mem_alphabet_iff]
        exact List.getElem_mem hip_s
      have hf_s'_iff : ∀ a, a ∈ alphabet s' ↔ f a ∈ alphabet s' :=
        perm_mapsTo_finset_iff hf_s'_sub
      have hg_s'_sub : ∀ a ∈ alphabet s', g a ∈ alphabet s' := by
        intro a ha
        rw [hgf_s' a ha]
        exact (perm_pow_mem_finset hf_s'_iff k a).mp ha
      have hg_s'_pow : ∀ (d : ℕ) (a : α), a ∈ alphabet s' → (g ^ d) a ∈ alphabet s' := by
        intro d
        induction d with
        | zero => intro a ha; simpa only [pow_zero, Equiv.Perm.coe_one, id_eq] using ha
        | succ d ih =>
          intro a ha
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hg_s'_sub _ (ih a ha)
      -- Show every character of t belongs to alphabet s'
      have ht_sub : alphabet t ⊆ alphabet s' := by
        intro c hc
        rw [mem_alphabet_iff] at hc
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        set d : ℕ := i / q
        set r : ℕ := i % q
        have hr_lt : r < q := Nat.mod_lt i hpos_q
        have hr_s : r < s.length := by omega
        have hr_dq : r + d * q = i := by
          have hdiv' := Nat.div_add_mod i q
          have : d * q + r = i := by
            rw [mul_comm]
            exact hdiv'
          omega
        have hiter := isPPeriodBy_iterate_getElem ht (i := r) (r := d) (by omega)
        have htr_mem : t[r]'(lt_of_lt_of_le hr_s hpre.length_le) ∈ alphabet s' := by
          rw [← hpre_get r hr_s, ← hs_eq_s', mem_alphabet_iff]
          exact List.getElem_mem hr_s
        have hti_eq : t[i] = (g ^ d) (t[r]'(lt_of_lt_of_le hr_s hpre.length_le)) := by
          convert hiter.symm using 2
          exact hr_dq.symm
        rw [hti_eq]
        exact hg_s'_pow d _ htr_mem
      have hcard_le : (alphabet t).card ≤ (alphabet s').card := Finset.card_le_card ht_sub
      omega
    -- Deduce g = f^k on alphabet t
    have hfk_inv : ∀ c ∈ alphabet t, (f ^ k) c ∈ alphabet t := by
      have hf_iff : ∀ c, c ∈ alphabet t ↔ f c ∈ alphabet t :=
        perm_mapsTo_finset_iff (fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
          exact hf_inv b hb)
      intro c hc
      exact (perm_pow_mem_finset hf_iff k c).mp hc
    have hgf_t : ∀ c ∈ alphabet t, g c = (f ^ k) c :=
      perm_eq_on_finset_of_card_sub_one
        (alphabet_subset_of_isInfix ((List.take_prefix L s).isInfix.trans hpre.isInfix))
        hs'_card hg_inv hfk_inv hgf_s'
    -- Verify IsPPeriodBy p f t by strong induction on index i
    rw [isPPeriodBy_iff_getElem]
    refine ⟨hpos_p, fun i hi ↦ ?_⟩
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hiq : i < q
      · by_cases hipq : i + p < q
        · have hip_s : i + p < s.length := by omega
          rw [← hpre_get i (by omega), ← hpre_get (i + p) hip_s]
          exact isPPeriodBy_getElem hs hip_s
        · let j : ℕ := i + p - q
          have hj_lt_p : j < p := by omega
          have hj_eq : j + (k - 1) * p = i := by
            have : (k - 1) * p + p = k * p := by
              have : k = (k - 1) + 1 := by omega
              conv_rhs => rw [this, add_mul, one_mul]
            omega
          have hiter := isPPeriodBy_iterate_getElem hs (i := j) (r := k - 1) (by omega)
          have hsi : s[i]'(by omega) = (f ^ (k - 1)) (s[j]'(by omega)) := by
            convert hiter.symm using 2
            exact hj_eq.symm
          have hfk_step : f ((f ^ (k - 1)) (s[j]'(by omega))) = (f ^ k) (s[j]'(by omega)) := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk_pos]
          have htj_mem : t[j]'(by omega) ∈ alphabet t := mem_alphabet_iff.mpr (List.getElem_mem _)
          have hgj : g (t[j]'(by omega)) = t[j + q]'(by omega) :=
            isPPeriodBy_getElem ht (by omega)
          calc f t[i] = f (s[i]'(by omega)) := by rw [← hpre_get i (by omega)]
            _ = f ((f ^ (k - 1)) (s[j]'(by omega))) := by rw [hsi]
            _ = (f ^ k) (s[j]'(by omega)) := hfk_step
            _ = (f ^ k) (t[j]'(by omega)) := by rw [hpre_get j (by omega)]
            _ = g (t[j]'(by omega)) := (hgf_t _ htj_mem).symm
            _ = t[j + q]'(by omega) := hgj
            _ = t[i + p] := by congr 1; omega
      · have hstep : f (t[i - q]'(by omega)) = t[(i - q) + p]'(by omega) :=
          ih (i - q) (by omega) (by omega)
        have htiq_mem : t[i - q]'(by omega) ∈ alphabet t :=
          mem_alphabet_iff.mpr (List.getElem_mem _)
        have hfti_mem : f (t[i - q]'(by omega)) ∈ alphabet t := hf_inv _ htiq_mem
        have hti : t[i] = g (t[i - q]'(by omega)) := by
          have := isPPeriodBy_getElem ht (i := i - q) (by omega)
          convert this.symm using 2
          omega
        have htip : t[i + p] = g (t[(i - q) + p]'(by omega)) := by
          have := isPPeriodBy_getElem ht (i := (i - q) + p) (by omega)
          convert this.symm using 2
          omega
        have hcomm_f : f ((f ^ k) (t[i - q]'(by omega))) =
            (f ^ k) (f (t[i - q]'(by omega))) := by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
        calc f t[i] = f (g (t[i - q]'(by omega))) := by rw [hti]
          _ = f ((f ^ k) (t[i - q]'(by omega))) := by rw [hgf_t _ htiq_mem]
          _ = (f ^ k) (f (t[i - q]'(by omega))) := hcomm_f
          _ = g (f (t[i - q]'(by omega))) := (hgf_t _ hfti_mem).symm
          _ = g (t[(i - q) + p]'(by omega)) := by rw [hstep]
          _ = t[i + p] := htip.symm
  · -- When |Σ_t| ≤ 1, hf_inv forces f to fix the unique character (if any) of t.
    rw [isPPeriodBy_iff_getElem]
    refine ⟨hpos_p, fun i hi ↦ ?_⟩
    have h1 : t[i] ∈ alphabet t := mem_alphabet_iff.mpr (List.getElem_mem _)
    have h2 : t[i + p] ∈ alphabet t := mem_alphabet_iff.mpr (List.getElem_mem hi)
    have h3 : f t[i] ∈ alphabet t := hf_inv _ h1
    exact Finset.card_le_one.mp (by omega) _ h3 _ h2

/-- **Lemma 8 (`lem:period-extension`, full-alphabet specialization):**
When every character of `Σ` occurs in `t` ($\Sigma = \Sigma_t$), `period_extension` requires no
explicit alphabet-invariance assumptions on `f` and `g`. -/
theorem period_extension_of_full_alphabet {t s : List α} {p q k : ℕ} {f g : Equiv.Perm α}
    (hfull : ∀ c : α, c ∈ t)
    (ht : IsPPeriodBy q g t) (hpre : s <+: t) (hs : IsPPeriodBy p f s)
    (hlen : p * ((alphabet t).card - 2) + q + 1 ≤ s.length)
    (hdiv : q = k * p) :
    IsPPeriodBy p f t :=
  period_extension ht hpre hs
    (fun c _ ↦ mem_alphabet_iff.mpr (hfull (f c)))
    (fun c _ ↦ mem_alphabet_iff.mpr (hfull (g c)))
    hlen hdiv

/-- **Lemma 8 (`lem:period-extension`, existential form):**
For any ambient alphabet `Σ` (without assuming $\Sigma = \Sigma_t$), if $q \parallel t$, $s$ is a
prefix of $t$ with $p \parallel s$, $p (|\Sigma_t| - 2) + q + 1 \le |s|$, and $q = k p$, then
$p \parallel t$. -/
theorem period_extension_exists {t s : List α} {p q k : ℕ}
    (ht : IsPPeriod q t) (hpre : s <+: t) (hs : IsPPeriod p s)
    (hlen : p * ((alphabet t).card - 2) + q + 1 ≤ s.length)
    (hdiv : q = k * p) :
    IsPPeriod p t := by
  obtain ⟨g, hg, hg_inv, _⟩ := exists_isPPeriodBy_mapsTo_alphabet ht
  rcases hs.exists_by with ⟨f₀, hf₀⟩
  have hU_sub : alphabet (s.take (s.length - p)) ⊆ alphabet t :=
    alphabet_subset_of_isInfix ((List.take_prefix _ s).isInfix.trans hpre.isInfix)
  have hf₀_maps : ∀ a ∈ alphabet (s.take (s.length - p)), f₀ a ∈ alphabet t := by
    intro a ha
    rw [mem_alphabet_iff] at ha
    have hmem : f₀ a ∈ (s.take (s.length - p)).map f₀ := List.mem_map_of_mem ha
    rw [hf₀.map_take_eq_drop] at hmem
    have h1 : f₀ a ∈ s := (List.drop_suffix p s).isInfix.subset hmem
    exact alphabet_subset_of_isInfix hpre.isInfix (mem_alphabet_iff.mpr h1)
  obtain ⟨f, hf_agree, hf_inv, _⟩ :=
    exists_perm_agree_mapsTo_finset f₀ _ (alphabet t) hU_sub hf₀_maps
  have hf : IsPPeriodBy p f s := by
    refine IsPPeriodBy.mk hf₀.pos ?_
    rw [← hf₀.map_take_eq_drop]
    exact List.map_congr_left fun a ha ↦ hf_agree a (mem_alphabet_iff.mpr ha)
  exact IsPPeriod.of_by (period_extension hg hpre hf hf_inv hg_inv hlen hdiv)

/-- Counterexample showing that in **Lemma 8 (`lem:period-extension`, `main.tex` L354–358)**, if
the ambient alphabet strictly contains $\Sigma_t$ ($\Sigma = \mathrm{Fin}\,4 \supsetneq
\Sigma_t = \{0, 1, 2\}$) and $f$ is not constrained to preserve $\Sigma_t$, then the fixed-$f$
conclusion $p \parallel_f t$ can fail even when all literal hypotheses hold ($t = 010201$,
$s = 01020$, $p = q = 2$, $k = 1$, $g = (1\;2)$, $f = (1\;2\;3)$). -/
theorem period_extension_counterexample_ambient :
    ∃ (t s : List (Fin 4)) (p q k : ℕ) (f g : Equiv.Perm (Fin 4)),
      IsPPeriodBy q g t ∧ s <+: t ∧ IsPPeriodBy p f s ∧
      p * ((alphabet t).card - 2) + q + 1 ≤ s.length ∧ q = k * p ∧
      ¬ IsPPeriodBy p f t := by
  let t : List (Fin 4) := [0, 1, 0, 2, 0, 1]
  let s : List (Fin 4) := [0, 1, 0, 2, 0]
  let f : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  let g : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  refine ⟨t, s, 2, 2, 1, f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsPPeriodBy.mk (by decide) (by decide)
  · exact ⟨[1], rfl⟩
  · exact IsPPeriodBy.mk (by decide) (by decide)
  · have hcard : (alphabet t).card = 3 := by
      simp only [t, alphabet_cons, alphabet_nil]
      decide
    rw [hcard]
    decide
  · decide
  · intro h
    have hget := isPPeriodBy_getElem h (i := 3) (by decide)
    have hval : f t[3] = 3 := by decide
    rw [hval] at hget
    exact absurd hget (by decide)

end OverlappingAndExtension

end Papers.arxiv_2408_04920

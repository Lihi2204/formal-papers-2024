module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Largest bipartite sub-matchings of a random ordered matching or a problem with
   socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02223.DyckTrace
public import Papers.arxiv_2402_02223.Errata

/-!
# Exact Enumeration of Ordered `2`-Matchings by Sock Number

Exact counts `countLe j n` (`s_{\le j}(n)`) and `countEq j n` (`s_j(n)`) of ordered `2`-matchings
on `2n` vertices with sock number at most `j` and exactly `j`, boundary exact values
`s_1(n) = 1` and `s_n(n) = n!`, the Dyck-trace run-length bound `longestRun ≤ 2`, the recurrence
`s_{\le 2}(n + 1) = 3 * s_{\le 2}(n)` yielding `s_{\le 2}(n) = 3^{n - 1}` and
`s_2(n) = 3^{n - 1} - 1`, and the formula `s_{n - 1}(n) = (n - 1)^2 * (n - 1)!` for Section 3 of
Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński, *Largest bipartite sub-matchings of a
random ordered matching or a problem with socks* (`arXiv:2402.02223v2`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.countLe`,
  `Papers.arxiv_2402_02223.OrderedMatching.countEq`,
  `Papers.arxiv_2402_02223.OrderedMatching.countLe_zero`,
  `Papers.arxiv_2402_02223.OrderedMatching.countEq_eq_countLe_sub`: counting functions
  `s_{\le j}(n)` and `s_j(n)` and their difference relation.
- `Papers.arxiv_2402_02223.OrderedMatching.countEq_one`,
  `Papers.arxiv_2402_02223.OrderedMatching.countLe_one`,
  `Papers.arxiv_2402_02223.OrderedMatching.bipartiteMatchingEquivPerm`,
  `Papers.arxiv_2402_02223.OrderedMatching.countEq_self`: boundary exact counts `s_1(n) = 1`,
  `s_{\le 1}(n) = 1`, and `s_n(n) = n!`.
- `Papers.arxiv_2402_02223.OrderedMatching.longestRun_le_two_of_sockNumber_le_two`,
  `Papers.arxiv_2402_02223.OrderedMatching.countLe_two_one`,
  `Papers.arxiv_2402_02223.OrderedMatching.countLe_two_succ`,
  `Papers.arxiv_2402_02223.OrderedMatching.countLe_two`,
  `Papers.arxiv_2402_02223.OrderedMatching.countEq_two`: run-length bound and exact
  enumeration for `j = 2`.
- `Papers.arxiv_2402_02223.OrderedMatching.countEq_pred`: exact enumeration
  `s_{n - 1}(n) = (n - 1)^2 * (n - 1)!`.

## Source correspondence

- `main.tex`, Section 3: `s_{\le j}(n)`, `s_j(n)`, `s_1(n) = 1`, `s_n(n) = n!`, run-length bound,
  `s_{\le 2}(n) = 3^{n - 1}`, `s_2(n) = 3^{n - 1} - 1`, and `s_{n - 1}(n) = (n - 1)^2 * (n - 1)!`.

## Formalization Notes

None for the stated enumeration identities and formulas; `countEq_pred` uses the sharp
characterization `sockNumber_eq_pred_iff_prefix_edges` from `Papers/arxiv_2402_02223/Errata.lean`.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset
open scoped Nat

namespace OrderedMatching

/-! ### 1. Sock-Number Counting Functions -/

section CountingDefs

/-- The number `s_{\le j}(n)` of ordered `2`-matchings of size `n` with sock number at most
`j`. -/
@[expose] def countLe (j n : ℕ) : ℕ :=
  #(Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.sockNumber ≤ j)

lemma countLe_def (j n : ℕ) :
    countLe j n = #(Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.sockNumber ≤ j) := rfl

/-- The number `s_j(n)` of ordered `2`-matchings of size `n` with sock number equal to `j`. -/
@[expose] def countEq (j n : ℕ) : ℕ :=
  #(Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.sockNumber = j)

lemma countEq_def (j n : ℕ) :
    countEq j n = #(Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.sockNumber = j) := rfl

/-- For `1 ≤ n`, no ordered `2`-matching of size `n` has sock number `0`, so `countLe 0 n = 0`. -/
theorem countLe_zero {n : ℕ} (hn : 1 ≤ n) : countLe 0 n = 0 := by
  rw [countLe_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M _; have h1 := M.one_le_sockNumber (by omega) hn; omega

/-- For `1 ≤ j`, `countEq j n` equals `countLe j n - countLe (j - 1) n`. -/
theorem countEq_eq_countLe_sub {j n : ℕ} (hj : 1 ≤ j) :
    countEq j n = countLe j n - countLe (j - 1) n := by
  rw [countEq_def, countLe_def, countLe_def]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.sockNumber ≤ j)
    (fun M ↦ M.sockNumber ≤ j - 1)
  have h1 : (Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.sockNumber ≤ j).filter
      (fun M ↦ M.sockNumber ≤ j - 1) =
      Finset.univ.filter (fun M : OrderedMatching 2 n ↦ M.sockNumber ≤ j - 1) := by
    ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h2 : (Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.sockNumber ≤ j).filter
      (fun M ↦ ¬ M.sockNumber ≤ j - 1) =
      Finset.univ.filter (fun M : OrderedMatching 2 n ↦ M.sockNumber = j) := by
    ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h1, h2] at hsplit; omega

end CountingDefs

/-! ### 2. Boundary Exact Values (`s_1(n) = 1` and `s_n(n) = n!`) -/

section BoundaryCounts

private lemma eq_of_partner_eq {n : ℕ} {M₁ M₂ : OrderedMatching 2 n}
    (h : ∀ x : Fin (2 * n), M₁.partner x = M₂.partner x) : M₁ = M₂ :=
  (equivPerfectMatching n).injective (Subtype.ext (Equiv.ext fun x ↦ by
    simpa [partner_def] using h x))

private lemma partner_injective {n : ℕ} (M : OrderedMatching 2 n) :
    Function.Injective M.partner :=
  fun _ _ h ↦ by simpa [M.partner_partner] using congrArg M.partner h

private lemma crossingEdges_two_bounds_enum {n : ℕ} {M : OrderedMatching 2 n} {k : ℕ}
    {a b : Fin (2 * n)} (hab : a < b)
    (he : ({a, b} : Finset (Fin (2 * n))) ∈ M.crossingEdges k) :
    (a : ℕ) < k ∧ k ≤ (b : ℕ) := by
  rcases mem_crossingEdges_iff.mp he with ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩
  rcases Finset.mem_inter.mp hx with ⟨hxe, hxp⟩
  rcases Finset.mem_sdiff.mp hy with ⟨hye, hyp⟩
  rw [mem_prefixFinset] at hxp hyp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxe hye
  have := Fin.lt_def.mp hab; omega

private def consecutivePartnerFun (n : ℕ) (x : Fin (2 * n)) : Fin (2 * n) :=
  if hx : x.1 % 2 = 0 then ⟨x.1 + 1, by omega⟩ else ⟨x.1 - 1, by omega⟩

private lemma consecutivePartnerFun_val (n : ℕ) (x : Fin (2 * n)) :
    (consecutivePartnerFun n x : ℕ) = if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1 := by
  unfold consecutivePartnerFun; split_ifs <;> rfl

private lemma consecutivePartnerFun_involutive (n : ℕ) :
    Function.Involutive (consecutivePartnerFun n) := fun x ↦ by
  ext; simp only [consecutivePartnerFun_val]; split_ifs <;> omega

private lemma consecutivePartnerFun_ne (n : ℕ) (x : Fin (2 * n)) :
    consecutivePartnerFun n x ≠ x := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [consecutivePartnerFun_val] at hv
  split_ifs at hv <;> omega

private def consecutiveMatching (n : ℕ) : OrderedMatching 2 n :=
  (equivPerfectMatching n).symm (TauCeti.PerfectMatching.ofInvolutive
    (consecutivePartnerFun_involutive n) (consecutivePartnerFun_ne n))

private lemma consecutiveMatching_partner (n : ℕ) (x : Fin (2 * n)) :
    (consecutiveMatching n).partner x = consecutivePartnerFun n x := by
  dsimp only [consecutiveMatching]
  rw [partner_equivPerfectMatching_symm, TauCeti.PerfectMatching.ofInvolutive_apply]

private lemma consecutiveMatching_sockNumber_le_one (n : ℕ) :
    (consecutiveMatching n).sockNumber ≤ 1 := by
  rw [sockNumber_def]; refine Finset.sup_le fun k _ ↦ ?_
  rw [sockuence_two_eq_card_crossingEdges, Finset.card_le_one]; intro e₁ he₁ e₂ he₂
  obtain ⟨a₁, b₁, hab₁, rfl, hpa₁, _, _⟩ :=
    min_max_pair_of_partner (Finset.filter_subset _ _ he₁)
  obtain ⟨a₂, b₂, hab₂, rfl, hpa₂, _, _⟩ :=
    min_max_pair_of_partner (Finset.filter_subset _ _ he₂)
  have h1 := crossingEdges_two_bounds_enum hab₁ he₁
  have h2 := crossingEdges_two_bounds_enum hab₂ he₂
  have hstep : ∀ {a b : Fin (2 * n)}, a < b → (consecutiveMatching n).partner a = b →
      (b : ℕ) = a.1 + 1 := fun hab hpa ↦ by
    have hp := congrArg Fin.val hpa
    rw [consecutiveMatching_partner, consecutivePartnerFun_val] at hp
    have := Fin.lt_def.mp hab; split_ifs at hp <;> omega
  have hb₁ := hstep hab₁ hpa₁; have hb₂ := hstep hab₂ hpa₂
  rw [show a₁ = a₂ from Fin.ext (by omega), show b₁ = b₂ from Fin.ext (by omega)]

private lemma eq_consecutiveMatching_of_sockNumber_le_one {n : ℕ} {M : OrderedMatching 2 n}
    (hM : M.sockNumber ≤ 1) : M = consecutiveMatching n := by
  have hzero : ∀ m ≤ n, M.crossingEdges (2 * m) = ∅ := fun m hm ↦ by
    have hs := (M.sockuence_le_sockNumber (2 * m)).trans hM
    rw [M.sockuence_eq_sub_mul_card_subset (2 * m), min_eq_left (by omega)] at hs
    have heven : M.sockuence (2 * m) = 0 := by
      rw [M.sockuence_eq_sub_mul_card_subset (2 * m), min_eq_left (by omega)]; omega
    rwa [M.sockuence_two_eq_card_crossingEdges (2 * m), Finset.card_eq_zero] at heven
  refine eq_of_partner_eq fun x ↦ ?_
  let m : ℕ := x.1 / 2
  have hbd : ∀ {u v : Fin (2 * n)} {k : ℕ}, k ≤ n → M.partner u = v → (u : ℕ) < 2 * k →
      2 * k ≤ (v : ℕ) → False := fun {u v k} hk huv hu hv ↦
    Finset.notMem_empty ({u, v} : Finset _) (hzero k hk ▸ mem_crossingEdges_iff.mpr
      ⟨M.mem_parts_two_iff.mpr ⟨u, by rw [huv]⟩,
        ⟨u, Finset.mem_inter.mpr ⟨by simp, mem_prefixFinset.mpr hu⟩⟩,
        ⟨v, Finset.mem_sdiff.mpr ⟨by simp, fun h ↦ by have := mem_prefixFinset.mp h; omega⟩⟩⟩)
  have hge : 2 * m ≤ (M.partner x).1 := not_lt.mp fun hlt ↦
    hbd (by omega) (M.partner_partner x) hlt (by omega)
  have hlt : (M.partner x).1 < 2 * (m + 1) := not_le.mp fun hge' ↦
    hbd (by omega) rfl (by omega) hge'
  have hne : (M.partner x : ℕ) ≠ x.1 := fun h ↦ M.partner_ne x (Fin.ext h)
  rw [consecutiveMatching_partner]; ext; rw [consecutivePartnerFun_val]; split_ifs <;> omega

/-- For `1 ≤ n`, there is a unique ordered `2`-matching of size `n` with sock number `1`, namely
the consecutive matching `A_1 A_1 A_2 A_2 ⋯ A_n A_n`. -/
theorem countEq_one {n : ℕ} (hn : 1 ≤ n) : countEq 1 n = 1 := by
  have heq : (Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.sockNumber = 1) =
      {consecutiveMatching n} := by
    ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hM ↦ eq_consecutiveMatching_of_sockNumber_le_one (by omega), fun h ↦ ?_⟩
    subst h
    have h1 := (consecutiveMatching n).one_le_sockNumber (by omega) hn
    have h2 := consecutiveMatching_sockNumber_le_one n; omega
  rw [countEq_def, heq, Finset.card_singleton]

/-- For `1 ≤ n`, `countLe 1 n = 1`. -/
theorem countLe_one {n : ℕ} (hn : 1 ≤ n) : countLe 1 n = 1 := by
  have hle : countLe 0 n ≤ countLe 1 n := Finset.card_le_card fun M hM ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢; omega
  have hdiff := countEq_eq_countLe_sub (j := 1) (n := n) le_rfl
  rw [countEq_one hn, countLe_zero hn] at hdiff; omega

private lemma bipartite_partner_split {n : ℕ} (M : OrderedMatching 2 n) (hM : M.sockNumber = n)
    (x : Fin (2 * n)) : (x : ℕ) < n ↔ n ≤ (M.partner x : ℕ) := by
  have hn1 : 1 ≤ n := by have := x.isLt; omega
  obtain ⟨k, _, hsk⟩ := M.exists_sockuence_eq_sockNumber (by omega)
  have hmin := M.sockuence_le_min (by omega) k
  rw [hM] at hsk; rw [hsk] at hmin
  have hsn : M.sockuence n = n := by simpa [show k = n by omega] using hsk
  have hall : M.crossingEdges n = M.parts := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by
      rw [← M.sockuence_two_eq_card_crossingEdges n, hsn, M.card_parts (by omega)])
  rcases mem_crossingEdges_iff.mp (hall ▸ M.mem_parts_two_iff.mpr ⟨x, rfl⟩) with
    ⟨_, ⟨u, hu⟩, ⟨v, hv⟩⟩
  rcases Finset.mem_inter.mp hu with ⟨hue, hup⟩
  rcases Finset.mem_sdiff.mp hv with ⟨hve, hvp⟩
  rw [mem_prefixFinset] at hup hvp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hue hve
  rcases hue with rfl | rfl <;> rcases hve with rfl | rfl <;> omega

private def permToBipartiteFun {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin (2 * n)) :
    Fin (2 * n) :=
  if hx : (x : ℕ) < n then ⟨n + (π ⟨x.1, hx⟩).1, by omega⟩
  else ⟨(π.symm ⟨x.1 - n, by omega⟩).1, by omega⟩

private lemma permToBipartiteFun_involutive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Involutive (permToBipartiteFun π) := fun x ↦ by
  let y := permToBipartiteFun π x; change permToBipartiteFun π y = x
  by_cases hx : (x : ℕ) < n
  · have hy : (y : ℕ) = n + (π ⟨x.1, hx⟩).1 := by simp [y, permToBipartiteFun, hx]
    ext; simp only [permToBipartiteFun, dite_eq_right (by omega : ¬ (y : ℕ) < n)]
    rw [show (⟨y.1 - n, by omega⟩ : Fin n) = π ⟨x.1, hx⟩ from Fin.ext (by dsimp; omega),
      π.symm_apply_apply]
  · have hy : (y : ℕ) = (π.symm ⟨x.1 - n, by omega⟩).1 := by simp [y, permToBipartiteFun, hx]
    have hlt : (y : ℕ) < n := hy ▸ (π.symm _).isLt
    ext; simp only [permToBipartiteFun, dite_eq_left hlt]
    rw [show (⟨y.1, hlt⟩ : Fin n) = π.symm ⟨x.1 - n, by omega⟩ from Fin.ext hy,
      π.apply_symm_apply]; dsimp; omega

private lemma permToBipartiteFun_ne {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin (2 * n)) :
    permToBipartiteFun π x ≠ x := fun h ↦ by
  have hv := congrArg Fin.val h
  by_cases hx : (x : ℕ) < n
  · simp [permToBipartiteFun, hx] at hv; omega
  · have hlt := (π.symm ⟨x.1 - n, by omega⟩).isLt; simp [permToBipartiteFun, hx] at hv; omega

private def bipartiteMatchingOfPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    {M : OrderedMatching 2 n // M.sockNumber = n} :=
  let M := (equivPerfectMatching n).symm
    (TauCeti.PerfectMatching.ofInvolutive (permToBipartiteFun_involutive π)
      (permToBipartiteFun_ne π))
  ⟨M, (M.sockNumber_eq_self_iff_isBipartiteSubmatching).mpr
    ⟨Subset.rfl, fun _ _ _ _ a _ b _ ha hb ↦ by
      have hp : ∀ x, M.partner x = permToBipartiteFun π x := fun x ↦ by
        dsimp only [M]
        rw [partner_equivPerfectMatching_symm, TauCeti.PerfectMatching.ofInvolutive_apply]
      rw [hp] at ha hb; have hha := Fin.lt_def.mp ha; have hhb := Fin.lt_def.mp hb
      have ha_lt : (a : ℕ) < n := by_contra fun h ↦ by
        have hlt := (π.symm ⟨a.1 - n, by omega⟩).isLt; simp [permToBipartiteFun, h] at hha; omega
      have hb_ge : n ≤ (b : ℕ) := by_contra fun h ↦ by
        have h' : (b : ℕ) < n := not_le.mp h
        simp only [permToBipartiteFun, dite_eq_left h'] at hhb; omega
      exact Fin.lt_def.mpr (lt_of_lt_of_le ha_lt hb_ge)⟩⟩

private lemma bipartiteMatchingOfPerm_partner {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : Fin (2 * n)) : (bipartiteMatchingOfPerm π).1.partner x = permToBipartiteFun π x := by
  dsimp only [bipartiteMatchingOfPerm]
  rw [partner_equivPerfectMatching_symm, TauCeti.PerfectMatching.ofInvolutive_apply]

/-- Bijection between bipartite ordered `2`-matchings (those with `sockNumber = n`) and
permutations of `Fin n`, recording how left endpoints `[n]` match with right endpoints
`[2n] \ [n]`. -/
def bipartiteMatchingEquivPerm (n : ℕ) :
    {M : OrderedMatching 2 n // M.sockNumber = n} ≃ Equiv.Perm (Fin n) where
  toFun M :=
    { toFun := fun i ↦
        ⟨(M.1.partner ⟨i.1, by omega⟩).1 - n, by
          have := (bipartite_partner_split M.1 M.2 ⟨i.1, by omega⟩).mp i.isLt; omega⟩
      invFun := fun j ↦
        ⟨(M.1.partner ⟨n + j.1, by omega⟩).1, by
          have hp := bipartite_partner_split M.1 M.2 (M.1.partner ⟨n + j.1, by omega⟩)
          rw [M.1.partner_partner] at hp; exact hp.mpr (by dsimp; omega)⟩
      left_inv := fun i ↦ by
        ext; dsimp only
        have hge := (bipartite_partner_split M.1 M.2 ⟨i.1, by omega⟩).mp i.isLt
        rw [show (⟨n + ((M.1.partner ⟨i.1, by omega⟩).1 - n), by omega⟩ : Fin (2 * n)) =
          M.1.partner ⟨i.1, by omega⟩ from Fin.ext (by dsimp; omega), M.1.partner_partner]
      right_inv := fun j ↦ by
        ext; dsimp only
        rw [show (⟨(M.1.partner ⟨n + j.1, by omega⟩).1, by omega⟩ : Fin (2 * n)) =
          M.1.partner ⟨n + j.1, by omega⟩ from Fin.ext rfl, M.1.partner_partner]; dsimp; omega }
  invFun := bipartiteMatchingOfPerm
  left_inv M := by
    apply Subtype.ext; refine eq_of_partner_eq fun x ↦ ?_; rw [bipartiteMatchingOfPerm_partner]
    by_cases hx : (x : ℕ) < n
    · simp only [permToBipartiteFun, dite_eq_left hx, Equiv.coe_fn_mk]
      have hge := (bipartite_partner_split M.1 M.2 x).mp hx; ext; dsimp; omega
    · simp only [permToBipartiteFun, dite_eq_right hx, Equiv.coe_fn_symm_mk]
      ext; dsimp only
      rw [show (⟨n + (x.1 - n), by omega⟩ : Fin (2 * n)) = x from Fin.ext (by dsimp; omega)]
  right_inv π := by
    ext i; dsimp only [Equiv.coe_fn_mk]; rw [bipartiteMatchingOfPerm_partner]
    have hi : ((⟨i.1, by omega⟩ : Fin (2 * n)) : ℕ) < n := i.isLt
    simp only [permToBipartiteFun, dite_eq_left hi]
    rw [show (⟨i.1, hi⟩ : Fin n) = i from Fin.ext rfl]; omega

/-- The number of ordered `2`-matchings of size `n` with sock number `n` equals `n !`. -/
theorem countEq_self (n : ℕ) : countEq n n = n ! := by
  rw [countEq_def, ← Fintype.card_subtype, Fintype.card_congr (bipartiteMatchingEquivPerm n),
    Fintype.card_perm, Fintype.card_fin]

end BoundaryCounts

/-! ### 3. Run-Length Bound and Exact Enumeration for `j = 2` -/

section SockNumberAtMostTwo

private lemma exists_append_replicate_of_le_longestRun {α : Type*} [DecidableEq α]
    {a : α} {m : ℕ} {w : List α} (hm : m ≤ w.longestRun a) :
    ∃ u v : List α, w = u ++ List.replicate m a ++ v := by
  induction w with
  | nil => simp only [List.longestRun_nil, Nat.le_zero] at hm; subst hm; exact ⟨[], [], rfl⟩
  | cons b w ih =>
    rw [List.longestRun_cons] at hm
    rcases le_max_iff.mp hm with hlead | htail
    · have hdecomp : ∀ l : List α, List.replicate (l.leadingRun a) a ++
          l.drop (l.leadingRun a) = l := fun l ↦ by
        induction l with
        | nil => simp
        | cons c xs ihxs =>
          by_cases hca : c = a
          · subst hca; simp [List.replicate_succ, ihxs]
          · simp [List.leadingRun_cons_of_ne hca]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlead
      refine ⟨[], List.replicate d a ++ (b :: w).drop ((b :: w).leadingRun a), ?_⟩
      rw [List.nil_append, ← List.append_assoc, ← List.replicate_add, ← hd, hdecomp]
    · obtain ⟨u, v, huv⟩ := ih htail
      exact ⟨b :: u, v, by rw [huv, List.cons_append, List.cons_append]⟩

/-- Every ordered `2`-matching `M` with `M.sockNumber ≤ 2` has longest `U`-run and longest `D`-run
of length at most `2` in its Dyck trace `M.dyckTrace`. -/
theorem longestRun_le_two_of_sockNumber_le_two {n : ℕ} {M : OrderedMatching 2 n}
    (hM : M.sockNumber ≤ 2) :
    M.dyckTrace.toList.longestRun DyckStep.U ≤ 2 ∧
      M.dyckTrace.toList.longestRun DyckStep.D ≤ 2 := by
  have hpref : ∀ k : ℕ, dyckPrefixHeight M.dyckTrace.toList k ≤ 2 := fun k ↦
    (dyckPrefixHeight_le_dyckHeight M.dyckTrace k).trans (M.sockNumber_eq_dyckHeight ▸ hM)
  have hUD : (DyckStep.U == DyckStep.D) = false := rfl
  have hDU : (DyckStep.D == DyckStep.U) = false := rfl
  refine ⟨?_, ?_⟩ <;> by_contra hgt
  · obtain ⟨u, v, huv⟩ := exists_append_replicate_of_le_longestRun (w := M.dyckTrace.toList)
      (a := DyckStep.U) (m := 3) (by omega)
    have hbal : u.count DyckStep.D ≤ u.count DyckStep.U := by
      have := M.dyckTrace.count_D_le_count_U u.length
      rwa [huv, List.append_assoc, List.take_left] at this
    have hk := hpref (u.length + 3)
    rw [dyckPrefixHeight_def, huv, List.take_left' (by simp), List.count_append,
      List.count_append] at hk
    simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte, hUD, Bool.false_eq_true] at hk
    omega
  · obtain ⟨u, v, huv⟩ := exists_append_replicate_of_le_longestRun (w := M.dyckTrace.toList)
      (a := DyckStep.D) (m := 3) (by omega)
    have hbal := M.dyckTrace.count_D_le_count_U (u.length + 3)
    rw [huv, List.take_left' (by simp), List.count_append, List.count_append] at hbal
    simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte, hDU,
      Bool.false_eq_true] at hbal
    have hk := hpref u.length
    rw [dyckPrefixHeight_def, huv, List.append_assoc, List.take_left] at hk; omega

/-- At `n = 1`, `countLe 2 1 = 1`. -/
theorem countLe_two_one : countLe 2 1 = 1 := by
  have huniv : (Finset.univ.filter fun M : OrderedMatching 2 1 ↦ M.sockNumber ≤ 2) =
      Finset.univ := by
    ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (M.sockNumber_le_mul (by omega)).trans (by norm_num)
  rw [countLe_def, huniv, Finset.card_univ, card_orderedMatching_two]; decide

private def orderIsoDeletePair {n : ℕ} (a b : Fin (2 * (n + 1))) (hab : a < b)
    (hb : (b : ℕ) ≤ 2) : {x : Fin (2 * (n + 1)) // x ≠ a ∧ x ≠ b} ≃o Fin (2 * n) where
  toFun x := if hx3 : (x.1 : ℕ) < 3 then ⟨0, by
      have := Fin.lt_def.mp hab; have := fun h ↦ x.2.1 (Fin.ext h)
      have := fun h ↦ x.2.2 (Fin.ext h); have := x.1.isLt; omega⟩
    else ⟨x.1.1 - 2, by have := x.1.isLt; omega⟩
  invFun j := if hj0 : j.1 = 0 then ⟨⟨3 - a.1 - b.1, by have := Fin.lt_def.mp hab; omega⟩,
      ⟨fun h ↦ by have := Fin.lt_def.mp hab; have hv := congrArg Fin.val h; dsimp at hv; omega,
       fun h ↦ by have := Fin.lt_def.mp hab; have hv := congrArg Fin.val h; dsimp at hv; omega⟩⟩
    else ⟨⟨j.1 + 2, by omega⟩,
      ⟨fun h ↦ by have := Fin.lt_def.mp hab; have hv := congrArg Fin.val h; dsimp at hv; omega,
       fun h ↦ by have := Fin.lt_def.mp hab; have hv := congrArg Fin.val h; dsimp at hv; omega⟩⟩
  left_inv x := by
    have := Fin.lt_def.mp hab
    have := fun h ↦ x.2.1 (Fin.ext h); have := fun h ↦ x.2.2 (Fin.ext h)
    by_cases hx3 : (x.1 : ℕ) < 3
    · simp only [dite_eq_left hx3, ↓reduceDIte]; ext; dsimp; omega
    · have hne0 : (⟨x.1.1 - 2, by have := x.1.isLt; omega⟩ : Fin (2 * n)).1 ≠ 0 := by dsimp; omega
      simp only [dite_eq_right hx3, dite_eq_right hne0]; ext; dsimp; omega
  right_inv j := by
    have := Fin.lt_def.mp hab
    by_cases hj0 : j.1 = 0
    · simp only [dite_eq_left hj0]; ext; simp only [dite_eq_left (by omega : 3 - a.1 - b.1 < 3)]
      omega
    · simp only [dite_eq_right hj0]; ext; simp only [dite_eq_right (by omega : ¬ j.1 + 2 < 3)]
      omega
  map_rel_iff' := by
    intro x y
    change ((if hx3 : (x.1 : ℕ) < 3 then _ else _ : Fin (2 * n)) : ℕ) ≤
      ((if hy3 : (y.1 : ℕ) < 3 then _ else _ : Fin (2 * n)) : ℕ) ↔ x.1.1 ≤ y.1.1
    have := Fin.lt_def.mp hab
    have := fun h ↦ x.2.1 (Fin.ext h); have := fun h ↦ x.2.2 (Fin.ext h)
    have := fun h ↦ y.2.1 (Fin.ext h); have := fun h ↦ y.2.2 (Fin.ext h)
    split_ifs <;> dsimp <;> omega

private noncomputable def deletePairMatchingEquiv {n : ℕ} (a b : Fin (2 * (n + 1)))
    (hab : a < b) (hb : (b : ℕ) ≤ 2) :
    {M : OrderedMatching 2 (n + 1) // M.partner a = b} ≃ OrderedMatching 2 n :=
  ((equivPerfectMatching (n + 1)).subtypeEquiv (fun M ↦ by simp [partner_def])).trans
    ((TauCeti.PerfectMatching.fiberEquiv hab.ne).trans
      ((TauCeti.PerfectMatching.congr (orderIsoDeletePair a b hab hb).toEquiv).trans
        (equivPerfectMatching n).symm))

private lemma card_crossingEdges_eq_filter_left {n : ℕ} (M : OrderedMatching 2 n) (k : ℕ) :
    #(M.crossingEdges k) =
      #(Finset.univ.filter fun u : Fin (2 * n) ↦
          u < M.partner u ∧ (u : ℕ) < k ∧ k ≤ (M.partner u : ℕ)) := by
  symm; refine Finset.card_bij (fun u _ ↦ ({u, M.partner u} : Finset (Fin (2 * n))))
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact mem_crossingEdges_iff.mpr ⟨M.mem_parts_two_iff.mpr ⟨u, rfl⟩,
        ⟨u, Finset.mem_inter.mpr ⟨by simp, mem_prefixFinset.mpr hu.2.1⟩⟩,
        ⟨M.partner u, Finset.mem_sdiff.mpr ⟨by simp, fun hm ↦
          absurd (mem_prefixFinset.mp hm) (not_lt.mpr hu.2.2)⟩⟩⟩)
    (fun u₁ hu₁ u₂ hu₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      rcases Finset.mem_insert.mp (h ▸ by simp : u₁ ∈ ({u₂, M.partner u₂} : Finset _)) with
        rfl | hEq
      · rfl
      · exact absurd (by simpa [Finset.mem_singleton.mp hEq, M.partner_partner] using hu₂.1)
          (lt_asymm hu₁.1))
    (fun e he ↦ by
      obtain ⟨a, b, hab, rfl, hpa, _, _⟩ := min_max_pair_of_partner (Finset.filter_subset _ _ he)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [hpa, hab, crossingEdges_two_bounds_enum hab he]⟩, by rw [hpa]⟩)

private lemma sockuence_eq_deletePair {n : ℕ} {a b : Fin (2 * (n + 1))} (hab : a < b)
    (hb : (b : ℕ) ≤ 2) (M : {M : OrderedMatching 2 (n + 1) // M.partner a = b})
    {k : ℕ} (hk : 3 ≤ k) :
    M.1.sockuence k = (deletePairMatchingEquiv a b hab hb M).sockuence (k - 2) := by
  let eIso := orderIsoDeletePair a b hab hb
  let M' := deletePairMatchingEquiv a b hab hb M
  have hval_lt : ∀ (x : {x : Fin (2 * (n + 1)) // x ≠ a ∧ x ≠ b}),
      ((eIso x : Fin (2 * n)) : ℕ) < k - 2 ↔ (x.1 : ℕ) < k := fun x ↦ by
    have := Fin.lt_def.mp hab
    have := fun h ↦ x.2.1 (Fin.ext h); have := fun h ↦ x.2.2 (Fin.ext h)
    dsimp only [eIso, orderIsoDeletePair, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    split_ifs <;> dsimp <;> omega
  have hpart : ∀ (x : {x : Fin (2 * (n + 1)) // x ≠ a ∧ x ≠ b}),
      M'.partner (eIso x) = eIso ⟨M.1.partner x.1, ((TauCeti.PerfectMatching.apply_ne_and_ne_iff
        (by simpa [partner_def] using M.2) x.1).mpr x.2)⟩ := fun x ↦ by
    rw [show M' = deletePairMatchingEquiv a b hab hb M from rfl, deletePairMatchingEquiv,
      Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, partner_equivPerfectMatching_symm,
      ← RelIso.coe_fn_toEquiv, TauCeti.PerfectMatching.congr_val_apply_apply]
    refine congrArg eIso (Subtype.ext ?_)
    rw [TauCeti.PerfectMatching.fiberEquiv_apply, TauCeti.PerfectMatching.restrict_apply_coe]; rfl
  rw [M.1.sockuence_two_eq_card_crossingEdges k, M'.sockuence_two_eq_card_crossingEdges (k - 2),
    card_crossingEdges_eq_filter_left, card_crossingEdges_eq_filter_left]
  refine Finset.card_bij
    (fun u hu ↦ eIso ⟨u, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨fun h ↦ by subst h; rw [M.2] at hu; have := Fin.lt_def.mp hab; omega,
        fun h ↦ by subst h; rw [M.1.partner_eq_comm.mp M.2] at hu; exact lt_asymm hab hu.1⟩⟩)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hpu_ne : M.1.partner u ≠ a ∧ M.1.partner u ≠ b :=
        ⟨fun h ↦ by rw [h] at hu; have := Fin.lt_def.mp hab; omega,
         fun h ↦ by rw [h] at hu; omega⟩
      rw [hpart ⟨u, _⟩]
      exact ⟨eIso.lt_iff_lt.mpr hu.1, (hval_lt _).mpr hu.2.1,
        not_lt.mp fun hlt ↦ not_lt.mpr hu.2.2 ((hval_lt ⟨M.1.partner u, hpu_ne⟩).mp hlt)⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (eIso.injective h))
    (fun u' hu' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
      let x := eIso.symm u'; have hex : eIso x = u' := eIso.apply_symm_apply u'
      have hpx_ne : M.1.partner x.1 ≠ a ∧ M.1.partner x.1 ≠ b :=
        (TauCeti.PerfectMatching.apply_ne_and_ne_iff
          (by simpa [partner_def] using M.2) x.1).mpr x.2
      rw [show M'.partner u' = eIso ⟨M.1.partner x.1, hpx_ne⟩ from hex ▸ hpart x] at hu'
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change x < ⟨M.1.partner x.1, hpx_ne⟩; rw [← eIso.lt_iff_lt, hex]; exact hu'.1,
        (hval_lt x).mp (by rw [hex]; exact hu'.2.1),
        not_lt.mp fun hlt ↦ not_lt.mpr hu'.2.2
          ((hval_lt ⟨M.1.partner x.1, hpx_ne⟩).mpr hlt)⟩, hex⟩)

private lemma card_filter_sockNumber_le_two_partner_eq {n : ℕ}
    {a b : Fin (2 * (n + 1))} (hab : a < b) (hb : (b : ℕ) ≤ 2) :
    #(Finset.univ.filter fun M : OrderedMatching 2 (n + 1) ↦
        M.sockNumber ≤ 2 ∧ M.partner a = b) = countLe 2 n := by
  have hiff : ∀ M : {M : OrderedMatching 2 (n + 1) // M.partner a = b},
      M.1.sockNumber ≤ 2 ↔ (deletePairMatchingEquiv a b hab hb M).sockNumber ≤ 2 := fun M ↦ by
    refine ⟨fun hM ↦ ?_, fun hM' ↦ ?_⟩ <;> rw [sockNumber_def]
    · refine Finset.sup_le fun k' hk' ↦ ?_; rw [Finset.mem_Icc] at hk'
      rw [← show k' + 2 - 2 = k' by omega, ← sockuence_eq_deletePair hab hb M (by omega)]
      exact (M.1.sockuence_le_sockNumber (k' + 2)).trans hM
    · refine Finset.sup_le fun k _ ↦ ?_
      by_cases hk2 : k ≤ 2
      · exact (M.1.sockuence_le_min (by omega) k).trans ((min_le_left _ _).trans hk2)
      · rw [sockuence_eq_deletePair hab hb M (by omega)]
        exact ((deletePairMatchingEquiv a b hab hb M).sockuence_le_sockNumber (k - 2)).trans hM'
  rw [countLe_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr <| (Equiv.subtypeEquivRight fun _ ↦ and_comm).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun M : OrderedMatching 2 (n + 1) ↦ M.partner a = b) (fun M ↦ M.sockNumber ≤ 2)).symm.trans
      ((deletePairMatchingEquiv a b hab hb).subtypeEquiv hiff)

/-- For `1 ≤ n`, `countLe 2 (n + 1) = 3 * countLe 2 n`. -/
theorem countLe_two_succ {n : ℕ} (hn : 1 ≤ n) : countLe 2 (n + 1) = 3 * countLe 2 n := by
  let v0 : Fin (2 * (n + 1)) := ⟨0, by omega⟩; let v1 : Fin (2 * (n + 1)) := ⟨1, by omega⟩
  let v2 : Fin (2 * (n + 1)) := ⟨2, by omega⟩
  have hv0 : (v0 : ℕ) = 0 := rfl; have hv1 : (v1 : ℕ) = 1 := rfl; have hv2 : (v2 : ℕ) = 2 := rfl
  let S_all := Finset.univ.filter fun M : OrderedMatching 2 (n + 1) ↦ M.sockNumber ≤ 2
  let S01 := Finset.univ.filter fun M : OrderedMatching 2 (n + 1) ↦
    M.sockNumber ≤ 2 ∧ M.partner v0 = v1
  let S02 := Finset.univ.filter fun M : OrderedMatching 2 (n + 1) ↦
    M.sockNumber ≤ 2 ∧ M.partner v0 = v2
  let S12 := Finset.univ.filter fun M : OrderedMatching 2 (n + 1) ↦
    M.sockNumber ≤ 2 ∧ M.partner v1 = v2
  have hunion : S_all = S01 ∪ (S02 ∪ S12) := by
    ext M; simp only [S_all, S01, S02, S12, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun hM ↦ ?_, fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    by_contra hnot
    have hemp : M.parts.filter (· ⊆ prefixFinset (2 * (n + 1)) 3) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro e he; rw [Finset.mem_filter] at he
      obtain ⟨a, b, hab, rfl, hpa, _, _⟩ := min_max_pair_of_partner he.1
      have ha : (a : ℕ) < 3 := mem_prefixFinset.mp (he.2 (by simp))
      have hb : (b : ℕ) < 3 := mem_prefixFinset.mp (he.2 (by simp))
      have := Fin.lt_def.mp hab
      have hcases : (a = v0 ∧ b = v1) ∨ (a = v0 ∧ b = v2) ∨ (a = v1 ∧ b = v2) := by
        simp only [Fin.ext_iff, hv0, hv1, hv2]; omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hs3 : M.sockuence 3 = 3 := by
      rw [M.sockuence_eq_sub_mul_card_subset 3, min_eq_left (by omega), hemp, Finset.card_empty]
    have := (M.sockuence_le_sockNumber 3).trans hM; omega
  have hdisj2 : Disjoint S02 S12 := Finset.disjoint_left.mpr fun M h1 h2 ↦ by
    simp only [S02, S12, Finset.mem_filter] at h1 h2
    have hv := congrArg Fin.val (M.partner_injective (h1.2.2.trans h2.2.2.symm))
    rw [hv0, hv1] at hv; omega
  have hdisj1 : Disjoint S01 (S02 ∪ S12) := Finset.disjoint_left.mpr fun M h1 h2 ↦ by
    simp only [S01, S02, S12, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with h2 | h2
    · have hv := congrArg Fin.val (h1.2.2.symm.trans h2.2.2); rw [hv1, hv2] at hv; omega
    · have hv := congrArg Fin.val ((M.partner_eq_comm.mp h1.2.2).symm.trans h2.2.2)
      rw [hv0, hv2] at hv; omega
  rw [countLe_def]; change #S_all = 3 * countLe 2 n
  rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    card_filter_sockNumber_le_two_partner_eq (Fin.lt_def.mpr (by rw [hv0, hv1]; omega))
      (by rw [hv1]; omega),
    card_filter_sockNumber_le_two_partner_eq (Fin.lt_def.mpr (by rw [hv0, hv2]; omega))
      (by rw [hv2]),
    card_filter_sockNumber_le_two_partner_eq (Fin.lt_def.mpr (by rw [hv1, hv2]; omega))
      (by rw [hv2])]
  omega

/-- For `1 ≤ n`, `countLe 2 n = 3 ^ (n - 1)`. -/
theorem countLe_two {n : ℕ} (hn : 1 ≤ n) : countLe 2 n = 3 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [countLe_two_one]
  | succ k hk ih =>
    rw [countLe_two_succ hk, ih, show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']

/-- For `1 ≤ n`, `countEq 2 n = 3 ^ (n - 1) - 1`. -/
theorem countEq_two {n : ℕ} (hn : 1 ≤ n) : countEq 2 n = 3 ^ (n - 1) - 1 := by
  rw [countEq_eq_countLe_sub (j := 2) (by omega), countLe_two hn, countLe_one hn]

end SockNumberAtMostTwo

/-! ### 4. Exact Enumeration of `s_{n - 1}(n) = (n - 1)^2 (n - 1)!` -/

section SockNumberPred

private lemma card_parts_split_half (n : ℕ) (M : OrderedMatching 2 n) :
    #(M.parts.filter (· ⊆ Finset.univ \ prefixFinset (2 * n) n)) =
      #(M.parts.filter (· ⊆ prefixFinset (2 * n) n)) := by
  let P0 := prefixFinset (2 * n) n; let Q0 := Finset.univ \ P0
  have hsum : ∀ (S : Finset (Fin (2 * n))),
      2 * #(M.parts.filter (· ⊆ S)) + #(M.parts.filter fun e ↦ #(e ∩ S) = 1) = #S := fun S ↦ by
    have hdisj : (M.parts : Set (Finset (Fin (2 * n)))).PairwiseDisjoint (· ∩ S) :=
      fun e₁ h₁ e₂ h₂ hne ↦ (M.toFinpartition.disjoint ((parts_def M).symm ▸ h₁)
        ((parts_def M).symm ▸ h₂) hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hbiU : M.parts.biUnion (· ∩ S) = S := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨fun ⟨_, _, _, hxS⟩ ↦ hxS, fun hxS ↦ ⟨{x, M.partner x},
        M.mem_parts_two_iff.mpr ⟨x, rfl⟩, by simp, hxS⟩⟩
    have hsplit : ∀ e ∈ M.parts, #(e ∩ S) =
        (if e ⊆ S then 2 else 0) + (if #(e ∩ S) = 1 then 1 else 0) := fun e he ↦ by
      have hc : #(e ∩ S) ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq
        (M.card_part e he)
      have hsub : e ⊆ S ↔ #(e ∩ S) = 2 := ⟨fun hs ↦ by
        rw [Finset.inter_eq_left.mpr hs, M.card_part e he], fun h2 ↦ Finset.inter_eq_left.mp
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [h2, M.card_part e he]))⟩
      split_ifs with hs h1
      · have := hsub.mp hs; omega
      · have := hsub.mp hs; omega
      · omega
      · have : #(e ∩ S) ≠ 2 := mt hsub.mpr hs; omega
    calc 2 * #(M.parts.filter (· ⊆ S)) + #(M.parts.filter fun e ↦ #(e ∩ S) = 1)
        = ∑ e ∈ M.parts, ((if e ⊆ S then 2 else 0) + (if #(e ∩ S) = 1 then 1 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero,
            Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const, Finset.sum_const,
            smul_eq_mul, smul_eq_mul, mul_comm _ 2, mul_one]
      _ = #(M.parts.biUnion (· ∩ S)) := by
          rw [Finset.card_biUnion hdisj]; exact (Finset.sum_congr rfl hsplit).symm
      _ = #S := congrArg Finset.card hbiU
  have h1 := hsum P0; have h2 := hsum Q0
  have hcross : M.parts.filter (fun e ↦ #(e ∩ P0) = 1) =
      M.parts.filter (fun e ↦ #(e ∩ Q0) = 1) := by
    refine Finset.filter_congr fun e he ↦ ?_
    have hd : Disjoint (e ∩ P0) (e ∩ Q0) := Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hu : (e ∩ P0) ∪ (e ∩ Q0) = e := by
      ext x; simp only [Q0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]; tauto
    have hadd := Finset.card_union_of_disjoint hd
    rw [hu, M.card_part e he] at hadd; omega
  have hP0 : #P0 = n := by rw [card_prefixFinset, min_eq_left (by omega)]
  have hQ0 : #Q0 = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hP0]; omega
  rw [← hcross, hQ0] at h2; rw [hP0] at h1
  change #(M.parts.filter (· ⊆ Q0)) = #(M.parts.filter (· ⊆ P0)); omega

private def splitFiber (n : ℕ) (p : Finset (Fin (2 * n)) × Finset (Fin (2 * n))) :
    Finset (OrderedMatching 2 n) :=
  Finset.univ.filter fun M ↦
    M.parts.filter (· ⊆ prefixFinset (2 * n) n) = {p.1} ∧
      M.parts.filter (· ⊆ Finset.univ \ prefixFinset (2 * n) n) = {p.2}

private lemma card_splitFiber {n : ℕ} {e e' : Finset (Fin (2 * n))}
    (he : e ∈ (prefixFinset (2 * n) n).powersetCard 2)
    (he' : e' ∈ (Finset.univ \ prefixFinset (2 * n) n).powersetCard 2) :
    #(splitFiber n (e, e')) = (n - 2)! := by
  let P0 := prefixFinset (2 * n) n; let Q0 := Finset.univ \ P0
  rcases Finset.mem_powersetCard.mp he with ⟨heP, he2⟩
  rcases Finset.mem_powersetCard.mp he' with ⟨he'Q, he'2⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp he'2
  have hP0 : #P0 = n := by rw [card_prefixFinset, min_eq_left (by omega)]
  have hQ0 : #Q0 = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hP0]; omega
  let A := P0 \ {a, b}; let B := Q0 \ {c, d}
  have hnotPQ : ∀ x ∈ P0, x ∉ Q0 := fun x hx hq ↦ (Finset.mem_sdiff.mp hq).2 hx
  have hcardA : #A = n - 2 := by rw [Finset.card_sdiff_of_subset heP, hP0, he2]
  have hcardB : #B = n - 2 := by rw [Finset.card_sdiff_of_subset he'Q, hQ0, he'2]
  have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun x hA hB ↦
    hnotPQ x (Finset.mem_sdiff.mp hA).1 (Finset.mem_sdiff.mp hB).1
  have hmem_part : ∀ x : Fin (2 * n), x = a ∨ x = b ∨ x = c ∨ x = d ∨ x ∈ A ∨ x ∈ B := fun x ↦ by
    by_cases h1 : x = a ∨ x = b; · rcases h1 with rfl | rfl <;> tauto
    by_cases h2 : x = c ∨ x = d; · rcases h2 with rfl | rfl <;> tauto
    by_cases hxP : x ∈ P0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Finset.mem_sdiff.mpr ⟨hxP, by simpa using h1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxP⟩, by simpa using h2⟩)))))
  have hBA_of : ∀ {M : OrderedMatching 2 n}, (∀ x ∈ A, M.partner x ∈ B) →
      ∀ y ∈ B, M.partner y ∈ A := fun {M} hAB y hy ↦ by
    have hbij : Finset.image M.partner A = B := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hAB)
      (by rw [Finset.card_image_of_injective _ M.partner_injective, hcardA, hcardB])
    obtain ⟨x, hxA, hpx⟩ := Finset.mem_image.mp (hbij.symm ▸ hy); rwa [← hpx, M.partner_partner]
  have hmem_fib : ∀ M : OrderedMatching 2 n, M ∈ splitFiber n ({a, b}, {c, d}) ↔
      M.partner a = b ∧ M.partner c = d ∧ (∀ x ∈ A, M.partner x ∈ B) := fun M ↦ by
    simp only [splitFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hMP, hMQ⟩ ↦ ?_, fun ⟨hpa, hpc, hAB⟩ ↦ ?_⟩
    · have hpair : ∀ {u v : Fin (2 * n)}, ({u, v} : Finset _) ∈ M.parts → M.partner u = v :=
        fun {u v} h ↦ by
          have hp := M.toFinpartition.part_eq_of_mem (by rwa [← parts_def M])
            (by simp : u ∈ {u, v})
          rw [M.part_eq_pair] at hp
          exact Finset.mem_singleton.mp ((Finset.mem_insert.mp
            (show M.partner u ∈ ({u, v} : Finset _) by rw [← hp]; simp)).resolve_left
            (M.partner_ne u))
      have habM : ({a, b} : Finset _) ∈ M.parts :=
        (Finset.mem_filter.mp (by rw [hMP]; simp : ({a, b} : Finset _) ∈ _)).1
      have hcdM : ({c, d} : Finset _) ∈ M.parts :=
        (Finset.mem_filter.mp (by rw [hMQ]; simp : ({c, d} : Finset _) ∈ _)).1
      refine ⟨hpair habM, hpair hcdM, fun x hx ↦ ?_⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hxP, hxab⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hpP ↦ ?_⟩,
        fun hmem ↦ ?_⟩
      · have hm : ({x, M.partner x} : Finset _) ∈ M.parts.filter (· ⊆ P0) :=
          Finset.mem_filter.mpr ⟨M.mem_parts_two_iff.mpr ⟨x, rfl⟩,
            Finset.insert_subset_iff.mpr ⟨hxP, Finset.singleton_subset_iff.mpr hpP⟩⟩
        rw [hMP, Finset.mem_singleton] at hm; exact hxab (hm ▸ by simp)
      · have hp := M.toFinpartition.part_eq_of_mem (by rwa [← parts_def M]) hmem
        rw [M.part_eq_pair] at hp; exact hnotPQ x hxP (he'Q (hp ▸ by simp [M.partner_partner]))
    · constructor <;> (ext p; simp only [Finset.mem_filter, Finset.mem_singleton])
      · refine ⟨fun ⟨hp, hsub⟩ ↦ ?_, fun h ↦ h ▸ ⟨M.mem_parts_two_iff.mpr ⟨a, hpa ▸ rfl⟩, heP⟩⟩
        obtain ⟨x, rfl⟩ := M.mem_parts_two_iff.mp hp
        have hxP : x ∈ P0 := hsub (by simp); have hpxP : M.partner x ∈ P0 := hsub (by simp)
        rcases hmem_part x with rfl | rfl | rfl | rfl | hA | hB
        · rw [hpa]
        · rw [M.partner_eq_comm.mp hpa, Finset.pair_comm]
        · exact absurd (he'Q (by simp)) (hnotPQ _ hxP)
        · exact absurd (he'Q (by simp)) (hnotPQ _ hxP)
        · exact absurd (Finset.mem_sdiff.mp (hAB x hA)).1 (hnotPQ _ hpxP)
        · exact absurd (Finset.mem_sdiff.mp hB).1 (hnotPQ _ hxP)
      · refine ⟨fun ⟨hp, hsub⟩ ↦ ?_, fun h ↦ h ▸ ⟨M.mem_parts_two_iff.mpr ⟨c, hpc ▸ rfl⟩, he'Q⟩⟩
        obtain ⟨x, rfl⟩ := M.mem_parts_two_iff.mp hp
        have hxQ : x ∈ Q0 := hsub (by simp); have hpxQ : M.partner x ∈ Q0 := hsub (by simp)
        rcases hmem_part x with rfl | rfl | rfl | rfl | hA | hB
        · exact absurd hxQ (hnotPQ _ (heP (by simp)))
        · exact absurd hxQ (hnotPQ _ (heP (by simp)))
        · rw [hpc]
        · rw [M.partner_eq_comm.mp hpc, Finset.pair_comm]
        · exact absurd hxQ (hnotPQ _ (Finset.mem_sdiff.mp hA).1)
        · exact absurd hpxQ (hnotPQ _ (Finset.mem_sdiff.mp (hBA_of hAB x hB)).1)
  have hcard : Fintype.card (↥A ≃ ↥B) = (n - 2)! := by
    let e1 : ↥A ≃ Fin (n - 2) := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, hcardA, Fintype.card_fin])
    let e2 : ↥B ≃ Fin (n - 2) := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, hcardB, Fintype.card_fin])
    rw [Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
  let g (f : ↥A ≃ ↥B) (x : Fin (2 * n)) : Fin (2 * n) :=
    if hx : x ∈ A then (f ⟨x, hx⟩).1 else if hy : x ∈ B then (f.symm ⟨x, hy⟩).1
    else if x = a then b else if x = b then a else if x = c then d else c
  have hg_val : ∀ f, (∀ {x} (hx : x ∈ A), g f x = (f ⟨x, hx⟩).1) ∧
      (∀ {y} (hy : y ∈ B), g f y = (f.symm ⟨y, hy⟩).1) ∧
      g f a = b ∧ g f b = a ∧ g f c = d ∧ g f d = c := fun f ↦ by
    have hnot : ∀ x ∈ ({a, b} : Finset _) ∪ {c, d}, x ∉ A ∧ x ∉ B := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 h1,
          fun h ↦ hnotPQ x (heP h1) (Finset.mem_sdiff.mp h).1⟩
      · exact ⟨fun h ↦ hnotPQ x (Finset.mem_sdiff.mp h).1 (he'Q h2),
          fun h ↦ (Finset.mem_sdiff.mp h).2 h2⟩
    have hne : ∀ x ∈ ({a, b} : Finset _), ∀ y ∈ ({c, d} : Finset _), x ≠ y :=
      fun x hx y hy h ↦ hnotPQ x (heP hx) (h ▸ he'Q hy)
    refine ⟨fun hx ↦ dite_eq_left hx, fun {y} hy ↦ by
        dsimp only [g]
        exact (dite_eq_right (Finset.disjoint_right.mp hdisj_AB hy)).trans (dite_eq_left hy),
      by dsimp only [g]; rw [dite_eq_right (hnot a (by simp)).1,
        dite_eq_right (hnot a (by simp)).2, ite_eq_left rfl],
      by dsimp only [g]; rw [dite_eq_right (hnot b (by simp)).1,
        dite_eq_right (hnot b (by simp)).2, ite_eq_right hab.symm, ite_eq_left rfl],
      by dsimp only [g]; rw [dite_eq_right (hnot c (by simp)).1,
        dite_eq_right (hnot c (by simp)).2, ite_eq_right (hne a (by simp) c (by simp)).symm,
        ite_eq_right (hne b (by simp) c (by simp)).symm, ite_eq_left rfl],
      by dsimp only [g]; rw [dite_eq_right (hnot d (by simp)).1,
        dite_eq_right (hnot d (by simp)).2, ite_eq_right (hne a (by simp) d (by simp)).symm,
        ite_eq_right (hne b (by simp) d (by simp)).symm, ite_eq_right hcd.symm]⟩
  have hg_inv : ∀ f, Function.Involutive (g f) := fun f x ↦ by
    rcases hg_val f with ⟨hA, hB, ha, hb, hc, hd⟩
    rcases hmem_part x with rfl | rfl | rfl | rfl | hx | hy
    · rw [ha, hb]
    · rw [hb, ha]
    · rw [hc, hd]
    · rw [hd, hc]
    · rw [hA hx, hB (f ⟨x, hx⟩).2]; exact congrArg Subtype.val (f.symm_apply_apply _)
    · rw [hB hy, hA (f.symm ⟨x, hy⟩).2]; exact congrArg Subtype.val (f.apply_symm_apply _)
  have hg_ne : ∀ f x, g f x ≠ x := fun f x ↦ by
    rcases hg_val f with ⟨hA, hB, ha, hb, hc, hd⟩
    rcases hmem_part x with rfl | rfl | rfl | rfl | hx | hy
    · exact ha.symm ▸ hab.symm
    · exact hb.symm ▸ hab
    · exact hc.symm ▸ hcd.symm
    · exact hd.symm ▸ hcd
    · rw [hA hx]; exact fun h ↦ Finset.disjoint_left.mp hdisj_AB hx (h ▸ (f ⟨x, hx⟩).2)
    · rw [hB hy]; exact fun h ↦ Finset.disjoint_right.mp hdisj_AB hy (h ▸ (f.symm ⟨x, hy⟩).2)
  let mkM (f : ↥A ≃ ↥B) : OrderedMatching 2 n :=
    (equivPerfectMatching n).symm (TauCeti.PerfectMatching.ofInvolutive (hg_inv f) (hg_ne f))
  have hmkP : ∀ f x, (mkM f).partner x = g f x := fun f x ↦ by
    dsimp only [mkM]
    rw [partner_equivPerfectMatching_symm, TauCeti.PerfectMatching.ofInvolutive_apply]
  rw [← hcard, ← Finset.card_univ]; symm
  refine Finset.card_bij (fun f _ ↦ mkM f)
    (fun f _ ↦ (hmem_fib (mkM f)).mpr ⟨by rw [hmkP, (hg_val f).2.2.1],
      by rw [hmkP, (hg_val f).2.2.2.2.1],
      fun x hx ↦ by rw [hmkP, (hg_val f).1 hx]; exact (f _).2⟩)
    (fun f₁ _ f₂ _ hM ↦ Equiv.ext fun x ↦ Subtype.ext <| by
      have hp := congrArg (fun M ↦ M.partner x.1) hM
      rwa [hmkP, hmkP, (hg_val f₁).1 x.2, (hg_val f₂).1 x.2] at hp)
    (fun M hM ↦ by
      rcases (hmem_fib M).mp hM with ⟨hpa, hpc, hAB⟩
      let f : ↥A ≃ ↥B :=
        { toFun := fun x ↦ ⟨M.partner x.1, hAB x.1 x.2⟩
          invFun := fun y ↦ ⟨M.partner y.1, hBA_of hAB y.1 y.2⟩
          left_inv := fun x ↦ Subtype.ext (M.partner_partner x.1)
          right_inv := fun y ↦ Subtype.ext (M.partner_partner y.1) }
      refine ⟨f, Finset.mem_univ f, eq_of_partner_eq fun x ↦ ?_⟩
      rw [hmkP]; rcases hg_val f with ⟨hA, hB, ha, hb, hc, hd⟩
      rcases hmem_part x with rfl | rfl | rfl | rfl | hx | hy
      · rw [ha, hpa]
      · rw [hb, M.partner_eq_comm.mp hpa]
      · rw [hc, hpc]
      · rw [hd, M.partner_eq_comm.mp hpc]
      · exact hA hx
      · exact hB hy)

private lemma filter_erase_empty_iff_mem {n : ℕ} {M : OrderedMatching 2 n}
    {S e : Finset (Fin (2 * n))} {v : Fin (2 * n)} (heSub : e ⊆ S)
    (hS : M.parts.filter (· ⊆ S) = {e}) :
    M.parts.filter (· ⊆ S.erase v) = ∅ ↔ v ∈ e := by
  have heM : e ∈ M.parts := (Finset.mem_filter.mp (by rw [hS]; simp : e ∈ _)).1
  refine ⟨fun hemp ↦ ?_, fun hv ↦ Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_⟩
  · by_contra hnot
    exact Finset.notMem_empty _ (hemp ▸ Finset.mem_filter.mpr
      ⟨heM, Finset.subset_erase.mpr ⟨heSub, hnot⟩⟩)
  · rcases Finset.mem_filter.mp hp with ⟨hpM, hpSub⟩
    have hm : p ∈ M.parts.filter (· ⊆ S) :=
      Finset.mem_filter.mpr ⟨hpM, hpSub.trans (Finset.erase_subset v S)⟩
    rw [hS, Finset.mem_singleton] at hm; subst hm
    exact (Finset.subset_erase.mp hpSub).2 hv

private lemma card_powersetCard_two_mem {N : ℕ} (S : Finset (Fin N)) {v : Fin N} (hv : v ∈ S) :
    #((S.powersetCard 2).filter fun e ↦ v ∈ e) = #S - 1 := by
  rw [← Finset.card_erase_of_mem hv]; symm
  refine Finset.card_bij (fun a _ ↦ ({a, v} : Finset (Fin N)))
    (fun a ha ↦ by
      rw [Finset.mem_erase] at ha; rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset_iff.mpr ⟨ha.2, Finset.singleton_subset_iff.mpr hv⟩,
        Finset.card_pair ha.1⟩, by simp⟩)
    (fun a₁ ha₁ a₂ _ h ↦
      (Finset.mem_insert.mp (h ▸ by simp : a₁ ∈ ({a₂, v} : Finset _))).resolve_right
        fun h' ↦ (Finset.mem_erase.mp ha₁).1 (Finset.mem_singleton.mp h'))
    (fun e he ↦ by
      rw [Finset.mem_filter, Finset.mem_powersetCard] at he
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_erase_of_mem he.2, he.1.2] : #(e.erase v) = 1)
      have hm : a ∈ e.erase v := by rw [ha]; simp
      exact ⟨a, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hm,
        he.1.1 (Finset.mem_of_mem_erase hm)⟩,
        by rw [← Finset.insert_erase he.2, ha, Finset.pair_comm]⟩)

/-- For `1 ≤ n`, the number of ordered `2`-matchings of size `n` with sock number `n - 1` equals
`(n - 1)^2 * (n - 1)!`. -/
theorem countEq_pred {n : ℕ} (hn : 1 ≤ n) : countEq (n - 1) n = (n - 1) ^ 2 * (n - 1)! := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have heq : (Finset.univ.filter fun M : OrderedMatching 2 1 ↦ M.sockNumber = 0) =
        Finset.univ.filter fun M : OrderedMatching 2 1 ↦ M.sockNumber ≤ 0 := by ext M; simp
    rw [Nat.sub_self, countEq_def, heq, ← countLe_def, countLe_zero hn]; simp
  let P0 := prefixFinset (2 * n) n; let Q0 := Finset.univ \ P0
  let v1 : Fin (2 * n) := ⟨n - 1, by omega⟩; let v2 : Fin (2 * n) := ⟨n, by omega⟩
  have hP0_er : prefixFinset (2 * n) (n - 1) = P0.erase v1 := by
    ext x; simp only [P0, v1, Finset.mem_erase, mem_prefixFinset, ne_eq, Fin.ext_iff]; omega
  have hQ0_er : ∀ p : Finset (Fin (2 * n)),
      (∀ x ∈ p, n + 1 ≤ Fin.val x) ↔ p ⊆ Q0.erase v2 := fun p ↦ by
    simp only [Q0, P0, v2, Finset.subset_iff, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
      true_and, mem_prefixFinset, ne_eq, Fin.ext_iff]
    exact ⟨fun h x hx ↦ ⟨by have := h x hx; omega, by have := h x hx; omega⟩,
      fun h x hx ↦ by have := h hx; omega⟩
  let S_pred := Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.sockNumber = n - 1
  let S1 := Finset.univ.filter fun M : OrderedMatching 2 n ↦
    #(M.parts.filter (· ⊆ P0)) = 1 ∧ M.parts.filter (· ⊆ P0.erase v1) = ∅
  let S2 := Finset.univ.filter fun M : OrderedMatching 2 n ↦
    #(M.parts.filter (· ⊆ P0)) = 1 ∧ M.parts.filter (· ⊆ P0.erase v1) ≠ ∅ ∧
      M.parts.filter (· ⊆ Q0.erase v2) = ∅
  have hunion : S_pred = S1 ∪ S2 := by
    ext M; simp only [S_pred, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, sockNumber_eq_pred_iff_prefix_edges M hn2, hP0_er, hQ0_er]; tauto
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.2
  have hP0 : #P0 = n := by rw [card_prefixFinset, min_eq_left (by omega)]
  have hQ0 : #Q0 = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hP0]; omega
  have hcard_biU : ∀ {A : Finset (Finset (Fin (2 * n)))} {B : Finset (Finset (Fin (2 * n)))},
      A ⊆ P0.powersetCard 2 → B ⊆ Q0.powersetCard 2 →
      #((A ×ˢ B).biUnion (splitFiber n)) = #A * #B * (n - 2)! := fun hA hB ↦ by
    rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| by
        rcases (Finset.mem_filter.mp h₁).2 with ⟨hP₁, hQ₁⟩
        rcases (Finset.mem_filter.mp h₂).2 with ⟨hP₂, hQ₂⟩
        exact Prod.ext (Finset.singleton_injective (hP₁.symm.trans hP₂))
          (Finset.singleton_injective (hQ₁.symm.trans hQ₂))),
      Finset.sum_congr rfl fun p hp ↦ card_splitFiber (hA (Finset.mem_product.mp hp).1)
        (hB (Finset.mem_product.mp hp).2), Finset.sum_const, Finset.card_product, smul_eq_mul]
  have hex_edges : ∀ {M : OrderedMatching 2 n}, #(M.parts.filter (· ⊆ P0)) = 1 →
      ∃ e ∈ P0.powersetCard 2, ∃ e' ∈ Q0.powersetCard 2, M ∈ splitFiber n (e, e') :=
    fun {M} h1 ↦ by
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    obtain ⟨e', he'⟩ := Finset.card_eq_one.mp ((card_parts_split_half n M).trans h1)
    have hm1 : e ∈ M.parts.filter (· ⊆ P0) := by rw [he]; simp
    have hm2 : e' ∈ M.parts.filter (· ⊆ Q0) := by rw [he']; simp
    exact ⟨e, Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hm1).2,
        M.card_part e (Finset.mem_filter.mp hm1).1⟩,
      e', Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hm2).2,
        M.card_part e' (Finset.mem_filter.mp hm2).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, he'⟩⟩
  let A1 := (P0.powersetCard 2).filter fun e ↦ v1 ∈ e; let B1 := Q0.powersetCard 2
  let A2 := (P0.powersetCard 2).filter fun e ↦ v1 ∉ e
  let B2 := (Q0.powersetCard 2).filter fun e' ↦ v2 ∈ e'
  have hS1_eq : S1 = (A1 ×ˢ B1).biUnion (splitFiber n) := by
    ext M; simp only [S1, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    refine ⟨fun ⟨h1, hemp⟩ ↦ ?_, fun ⟨e, e', ⟨he, _⟩, hfib⟩ ↦ ?_⟩
    · obtain ⟨e, he, e', he', hfib⟩ := hex_edges h1
      exact ⟨e, e', ⟨Finset.mem_filter.mpr ⟨he, (filter_erase_empty_iff_mem
        (Finset.mem_powersetCard.mp he).1 (Finset.mem_filter.mp hfib).2.1).mp hemp⟩, he'⟩, hfib⟩
    · rcases (Finset.mem_filter.mp hfib).2 with ⟨hMP, _⟩
      rcases Finset.mem_filter.mp he with ⟨he_pow, hv1⟩
      exact ⟨by rw [hMP, Finset.card_singleton],
        (filter_erase_empty_iff_mem (Finset.mem_powersetCard.mp he_pow).1 hMP).mpr hv1⟩
  have hS2_eq : S2 = (A2 ×ˢ B2).biUnion (splitFiber n) := by
    ext M; simp only [S2, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    refine ⟨fun ⟨h1, hne, hemp⟩ ↦ ?_, fun ⟨e, e', ⟨he, he'⟩, hfib⟩ ↦ ?_⟩
    · obtain ⟨e, he, e', he', hfib⟩ := hex_edges h1
      rcases (Finset.mem_filter.mp hfib).2 with ⟨hMP, hMQ⟩
      exact ⟨e, e', ⟨Finset.mem_filter.mpr ⟨he, fun hv ↦ hne
        ((filter_erase_empty_iff_mem (Finset.mem_powersetCard.mp he).1 hMP).mpr hv)⟩,
        Finset.mem_filter.mpr ⟨he',
          (filter_erase_empty_iff_mem (Finset.mem_powersetCard.mp he').1 hMQ).mp hemp⟩⟩, hfib⟩
    · rcases (Finset.mem_filter.mp hfib).2 with ⟨hMP, hMQ⟩
      rcases Finset.mem_filter.mp he with ⟨he_pow, hv1⟩
      rcases Finset.mem_filter.mp he' with ⟨he'_pow, hv2⟩
      exact ⟨by rw [hMP, Finset.card_singleton], fun hemp ↦ hv1
          ((filter_erase_empty_iff_mem (Finset.mem_powersetCard.mp he_pow).1 hMP).mp hemp),
        (filter_erase_empty_iff_mem (Finset.mem_powersetCard.mp he'_pow).1 hMQ).mpr hv2⟩
  have hv1P : v1 ∈ P0 := mem_prefixFinset.mpr (by simp only [v1]; omega)
  have hA2 : #A2 = (n - 1).choose 2 := by
    have heq : A2 = (P0.erase v1).powersetCard 2 := by
      ext e
      simp only [A2, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
    rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem hv1P, hP0]
  have hv2Q : v2 ∈ Q0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    rw [mem_prefixFinset]; simp only [v2]; omega⟩
  rw [countEq_def]; change #S_pred = (n - 1) ^ 2 * (n - 1)!
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS1_eq, hS2_eq,
    hcard_biU (Finset.filter_subset _ _) Subset.rfl,
    hcard_biU (Finset.filter_subset _ _) (Finset.filter_subset _ _),
    card_powersetCard_two_mem P0 hv1P, Finset.card_powersetCard, hA2,
    card_powersetCard_two_mem Q0 hv2Q, hP0, hQ0]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, Nat.factorial_succ]
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_
  have hc1 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 2)).two_dvd]; simp
  have hc2 : 2 * (m + 1).choose 2 = (m + 1) * m := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd]; simp
  calc 2 * ((m + 1) * (m + 2).choose 2 * m ! + (m + 1).choose 2 * (m + 1) * m !)
      = (m + 1) * (2 * (m + 2).choose 2) * m ! +
          (2 * (m + 1).choose 2) * (m + 1) * m ! := by ring
    _ = (m + 1) * ((m + 2) * (m + 1)) * m ! + ((m + 1) * m) * (m + 1) * m ! := by rw [hc1, hc2]
    _ = 2 * ((m + 1) ^ 2 * ((m + 1) * m !)) := by ring

end SockNumberPred

end OrderedMatching

end Papers.arxiv_2402_02223

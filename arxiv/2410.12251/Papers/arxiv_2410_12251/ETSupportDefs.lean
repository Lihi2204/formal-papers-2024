module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.AlgebraHelpers
import Papers.arxiv_2410_12251.PrelimsBounds
import Mathlib.Algebra.CharP.Defs

/-!
# Definitions and Structured Clause Support for $\mathrm{ETsupport}$ (Section 5 & Appendix D)

This module defines the variable layout, combinatorial subset families $P \sqcup Q$, degree
schedule, and reduction polynomial $f(\mathbf{w})$ of Section 5 (`ETCSP.tex`) and Appendix D
(`Appendix.tex` §D) for every constant support bound $\sigma \ge 5$ (even and odd), together with
their degree bounds and exact structured-transform clause-support formulas.
-/

public section

namespace Papers.arxiv_2410_12251

open MvPolynomial

/-! ### Variable indexing, subset families, degree schedule, and polynomial definitions -/

section ETSupportDefs

/-- Index of variable $y_i$ ($i \in \mathrm{Fin}\, n$) in `Fin (2 * n + (σ - 5))`. -/
@[expose] def etSupIdxY (n σ : ℕ) (i : Fin n) : Fin (2 * n + (σ - 5)) :=
  ⟨2 * i.1, by omega⟩

/-- Index of variable $x_i$ ($i \in \mathrm{Fin}\, n$) in `Fin (2 * n + (σ - 5))`. -/
@[expose] def etSupIdxX (n σ : ℕ) (i : Fin n) : Fin (2 * n + (σ - 5)) :=
  ⟨2 * i.1 + 1, by omega⟩

/-- Index of auxiliary variable $z_t$ ($t \in \mathrm{Fin}\, (\sigma - 5)$) in
`Fin (2 * n + (σ - 5))`. Empty when `σ = 5`. -/
@[expose] def etSupIdxZ (n σ : ℕ) (t : Fin (σ - 5)) : Fin (2 * n + (σ - 5)) :=
  ⟨2 * n + t.1, by omega⟩

/-- Enumeration of $\vecx \sqcup \vecz$ as natural-number indices in `Fin (2 * n + (σ - 5))`. -/
@[expose] def etSupXZVal (n j : ℕ) : ℕ :=
  if j < n then 2 * j + 1 else 2 * n + (j - n)

/-- Enumeration of $\vecx \sqcup \vecz$ as an embedding into `Fin (2 * n + (σ - 5))`. -/
@[expose] def etSupXZ (n σ : ℕ) (j : Fin (n + (σ - 5))) : Fin (2 * n + (σ - 5)) :=
  ⟨etSupXZVal n j.1, by unfold etSupXZVal; split_ifs <;> omega⟩

theorem etSupIdxY_val (n σ : ℕ) (i : Fin n) : (etSupIdxY n σ i).1 = 2 * i.1 := rfl

theorem etSupIdxX_val (n σ : ℕ) (i : Fin n) : (etSupIdxX n σ i).1 = 2 * i.1 + 1 := rfl

theorem etSupIdxZ_val (n σ : ℕ) (t : Fin (σ - 5)) : (etSupIdxZ n σ t).1 = 2 * n + t.1 := rfl

theorem etSupXZVal_eq (n j : ℕ) :
    etSupXZVal n j = if j < n then 2 * j + 1 else 2 * n + (j - n) := rfl

theorem etSupXZ_val (n σ : ℕ) (j : Fin (n + (σ - 5))) :
    (etSupXZ n σ j).1 = etSupXZVal n j.1 := rfl

theorem etSupIdxY_injective (n σ : ℕ) : Function.Injective (etSupIdxY n σ) := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp only [etSupIdxY] at this; omega

theorem etSupIdxX_injective (n σ : ℕ) : Function.Injective (etSupIdxX n σ) := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp only [etSupIdxX] at this; omega

theorem etSupIdxZ_injective (n σ : ℕ) : Function.Injective (etSupIdxZ n σ) := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp only [etSupIdxZ] at this; omega

theorem etSupIdxY_ne_X (n σ : ℕ) (i j : Fin n) : etSupIdxY n σ i ≠ etSupIdxX n σ j := by
  intro h; have := congrArg Fin.val h; dsimp only [etSupIdxY, etSupIdxX] at this; omega

theorem etSupIdxY_ne_Z (n σ : ℕ) (i : Fin n) (t : Fin (σ - 5)) :
    etSupIdxY n σ i ≠ etSupIdxZ n σ t := by
  intro h; have := congrArg Fin.val h; dsimp only [etSupIdxY, etSupIdxZ] at this; omega

theorem etSupIdxX_ne_Z (n σ : ℕ) (i : Fin n) (t : Fin (σ - 5)) :
    etSupIdxX n σ i ≠ etSupIdxZ n σ t := by
  intro h; have := congrArg Fin.val h; dsimp only [etSupIdxX, etSupIdxZ] at this; omega

theorem etSupXZVal_strictMono (n : ℕ) : StrictMono (etSupXZVal n) := by
  intro a b hab; unfold etSupXZVal; split_ifs <;> omega

theorem etSupXZ_injective (n σ : ℕ) : Function.Injective (etSupXZ n σ) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  exact (etSupXZVal_strictMono n).injective this

/-- All strictly increasing `k`-element lists of natural numbers in `[lo, hi)`. -/
@[expose] def rangeKSubsets : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | k + 1, lo, hi =>
    (List.range (hi - lo)).flatMap fun d =>
      (rangeKSubsets k (lo + d + 1) hi).map ((lo + d) :: ·)

theorem rangeKSubsets_zero (lo hi : ℕ) : rangeKSubsets 0 lo hi = [[]] := rfl

theorem rangeKSubsets_succ (k lo hi : ℕ) :
    rangeKSubsets (k + 1) lo hi =
      (List.range (hi - lo)).flatMap fun d =>
        (rangeKSubsets k (lo + d + 1) hi).map ((lo + d) :: ·) := rfl

theorem mem_rangeKSubsets_iff {k lo hi : ℕ} {l : List ℕ} :
    l ∈ rangeKSubsets k lo hi ↔
      l.length = k ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, lo ≤ x ∧ x < hi := by
  induction k generalizing lo l with
  | zero =>
    simp only [rangeKSubsets, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [rangeKSubsets, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨d, hd, rest, hrest, rfl⟩
      obtain ⟨hlen, hp, hbd⟩ := ih.1 hrest
      refine ⟨by simp [hlen], List.pairwise_cons.2 ⟨fun x hx => by
        have := (hbd x hx).1; omega, hp⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hxt
      · omega
      · have := hbd x hxt; omega
    · rintro ⟨hlen, hp, hbd⟩
      cases l with
      | nil => simp at hlen
      | cons a rest =>
        rw [List.length_cons] at hlen
        rw [List.pairwise_cons] at hp
        have ha := hbd a (by simp)
        refine ⟨a - lo, by omega, rest, ?_, by simp; omega⟩
        rw [ih]
        refine ⟨by omega, hp.2, fun x hx => ?_⟩
        have hxlt := hp.1 x hx
        have hxbd := hbd x (List.mem_cons_of_mem _ hx)
        omega

/-- Family $P$ of all $\sigma$-element subsets of $\vecx \sqcup \vecz$ (`ETCSP.tex:11`). -/
@[expose] def etSupPSets (n σ : ℕ) : List (List ℕ) :=
  (rangeKSubsets σ 0 (n + (σ - 5))).map fun l => l.map (etSupXZVal n)

theorem etSupPSets_eq (n σ : ℕ) :
    etSupPSets n σ = (rangeKSubsets σ 0 (n + (σ - 5))).map fun l => l.map (etSupXZVal n) := rfl

/-- Family $Q$ of $\sigma$-element paired subsets of $\vecx \sqcup \vecy$ (`ETCSP.tex:14-15`),
handling both even $\sigma$ and odd $\sigma$. -/
@[expose] def etSupQSets (n σ : ℕ) : List (List ℕ) :=
  if σ % 2 = 0 then
    (rangeKSubsets (σ / 2) 0 n).map fun l => l.flatMap fun i => [2 * i, 2 * i + 1]
  else
    (rangeKSubsets (σ / 2 + 1) 0 n).flatMap fun s =>
      s.map fun r => s.flatMap fun i => if i = r then [2 * i + 1] else [2 * i, 2 * i + 1]

theorem etSupQSets_eq (n σ : ℕ) :
    etSupQSets n σ =
      if σ % 2 = 0 then
        (rangeKSubsets (σ / 2) 0 n).map fun l => l.flatMap fun i => [2 * i, 2 * i + 1]
      else
        (rangeKSubsets (σ / 2 + 1) 0 n).flatMap fun s =>
          s.map fun r => s.flatMap fun i => if i = r then [2 * i + 1] else [2 * i, 2 * i + 1] := rfl

/-- Combined ordered list $P \sqcup Q$ of $\sigma$-element variable subsets. -/
@[expose] def etSupPQSets (n σ : ℕ) : List (List ℕ) :=
  etSupPSets n σ ++ etSupQSets n σ

theorem etSupPQSets_eq (n σ : ℕ) :
    etSupPQSets n σ = etSupPSets n σ ++ etSupQSets n σ := rfl

/-- Degree exponent $\star$ assigned to the $t$-th monomial in $P \sqcup Q$ (`Appendix.tex` §D.6):
`σ + 1 + t` in characteristic `0`, and `p ^ (t + 1) - 1` in prime characteristic `p ≥ 2`. -/
@[expose] def etSupDeg (p σ t : ℕ) : ℕ :=
  if 2 ≤ p then p ^ (t + 1) - 1 else σ + 1 + t

theorem etSupDeg_eq (p σ t : ℕ) :
    etSupDeg p σ t = if 2 ≤ p then p ^ (t + 1) - 1 else σ + 1 + t := rfl

theorem etSupDeg_ge {p σ : ℕ} (hp : p = 0 ∨ σ + 1 < p) (t : ℕ) :
    σ + 1 ≤ etSupDeg p σ t := by
  unfold etSupDeg
  rcases hp with rfl | hgt
  · simp
  · have h2 : 2 ≤ p := by omega
    simp only [h2, ↓reduceIte]
    have hpow : p ≤ p ^ (t + 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem etSupDeg_strictMono {p σ : ℕ} (hp : p = 0 ∨ 2 ≤ p) :
    StrictMono (etSupDeg p σ) := by
  intro a b hab
  unfold etSupDeg
  rcases hp with rfl | h2
  · simp only [show ¬(2 ≤ 0) by decide, ↓reduceIte]; omega
  · simp only [h2, ↓reduceIte]
    have hlt : p ^ (a + 1) < p ^ (b + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpos : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
    omega

theorem etSupDeg_claim22 {F : Type*} [Field F] {σ : ℕ}
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) (t : ℕ) :
    CharZero F ∨ ∃ p : ℕ, CharP F p ∧ p.Prime ∧
      (etSupDeg (ringChar F) σ t < p ∨ (σ + 1 < p ∧
        ∃ k : ℕ, etSupDeg (ringChar F) σ t = p ^ k - 1)) := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · refine Or.inr ⟨ringChar F, ringChar.charP F, hp, Or.inr ⟨?_, t + 1, ?_⟩⟩
    · rcases hchar with h0 | hgt
      · exact absurd h0 hp.ne_zero
      · exact hgt
    · unfold etSupDeg; simp [hp.two_le]
  · have : CharP F 0 := by simpa [h0] using ringChar.charP F
    exact Or.inl (CharP.charP_to_charZero F)

theorem etSupPSets_prop {n σ : ℕ} {S : List ℕ} (hS : S ∈ etSupPSets n σ) :
    S.length = σ ∧ S.Pairwise (· < ·) ∧ ∀ v ∈ S, v < 2 * n + (σ - 5) := by
  rw [etSupPSets, List.mem_map] at hS
  obtain ⟨l, hl, rfl⟩ := hS
  obtain ⟨hlen, hp, hbd⟩ := mem_rangeKSubsets_iff.1 hl
  refine ⟨by simp [hlen], ?_, ?_⟩
  · exact hp.map (etSupXZVal n) fun _ _ h => etSupXZVal_strictMono n h
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    have := (hbd j hj).2
    unfold etSupXZVal; split_ifs <;> omega

private theorem pairwise_flatMap_pair_of_lt {l : List ℕ} (hp : l.Pairwise (· < ·))
    (f : ℕ → List ℕ) (hself : ∀ a, (f a).Pairwise (· < ·))
    (hcross : ∀ a b, a < b → ∀ x ∈ f a, ∀ y ∈ f b, x < y) :
    (l.flatMap f).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at hp
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hself a, ih hp.2, fun x hx y hy => ?_⟩
    obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.1 hy
    exact hcross a b (hp.1 b hb) x hx y hyb

theorem etSupQSets_prop {n σ : ℕ} {S : List ℕ} (hS : S ∈ etSupQSets n σ) :
    S.length = σ ∧ S.Pairwise (· < ·) ∧ ∀ v ∈ S, v < 2 * n + (σ - 5) := by
  unfold etSupQSets at hS
  split_ifs at hS with heven
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hS
    obtain ⟨hlen, hp, hbd⟩ := mem_rangeKSubsets_iff.1 hl
    have hlen_fm_gen : ∀ l' : List ℕ, (l'.flatMap fun i => [2 * i, 2 * i + 1]).length =
        2 * l'.length := by
      intro l'
      induction l' with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        simp; omega
    have hlen_fm := hlen_fm_gen l
    refine ⟨by omega, ?_, ?_⟩
    · exact pairwise_flatMap_pair_of_lt hp _ (fun a => by simp) (fun a b hab x hx y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega)
    · intro v hv
      obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.1 hv
      have := (hbd i hi).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi
      rcases hvi with rfl | rfl <;> omega
  · obtain ⟨s, hs, hr⟩ := List.mem_flatMap.1 hS
    obtain ⟨r, hrs, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hlen, hp, hbd⟩ := mem_rangeKSubsets_iff.1 hs
    have hnd : s.Nodup := hp.imp ne_of_lt
    have hlen_fm : ∀ (l : List ℕ), l.Nodup →
        (l.flatMap fun i => if i = r then [2 * i + 1] else [2 * i, 2 * i + 1]).length =
          2 * l.length - if r ∈ l then 1 else 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hnd'
        rw [List.nodup_cons] at hnd'
        rw [List.flatMap_cons, List.length_append, ih hnd'.2, List.length_cons]
        by_cases har : a = r
        · subst har
          have hnot : a ∉ as := hnd'.1
          simp [hnot]; omega
        · have hmem : (r ∈ a :: as) ↔ (r ∈ as) := by simp [Ne.symm har]
          simp only [har, ↓reduceIte, List.length_cons, List.length_nil, hmem]
          split_ifs with hras
          · have hpos : 1 ≤ as.length := List.length_pos_of_mem hras
            omega
          · omega
    have hlen_s := hlen_fm s hnd
    simp only [hrs, ↓reduceIte, hlen] at hlen_s
    refine ⟨by omega, ?_, ?_⟩
    · refine pairwise_flatMap_pair_of_lt hp _ (fun a => by split_ifs <;> simp)
        (fun a b hab x hx y hy => ?_)
      have hx' : x = 2 * a ∨ x = 2 * a + 1 := by
        split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        · exact Or.inr hx
        · exact hx
      have hy' : y = 2 * b ∨ y = 2 * b + 1 := by
        split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        · exact Or.inr hy
        · exact hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> omega
    · intro v hv
      obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.1 hv
      have := (hbd i hi).2
      split_ifs at hvi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi
      · subst hvi; omega
      · rcases hvi with rfl | rfl <;> omega

theorem etSupPQSets_prop {n σ : ℕ} {S : List ℕ} (hS : S ∈ etSupPQSets n σ) :
    S.length = σ ∧ S.Pairwise (· < ·) ∧ ∀ v ∈ S, v < 2 * n + (σ - 5) := by
  rcases List.mem_append.1 hS with hP | hQ
  · exact etSupPSets_prop hP
  · exact etSupQSets_prop hQ

/-- Convert a list of variable indices `< N` into a `Finset (Fin N)`. -/
@[expose] def listToFinsetFin (N : ℕ) (S : List ℕ) : Finset (Fin N) :=
  (S.filterMap fun v => if h : v < N then some ⟨v, h⟩ else none).toFinset

theorem mem_listToFinsetFin_iff {N : ℕ} {S : List ℕ} {v : Fin N} :
    v ∈ listToFinsetFin N S ↔ v.1 ∈ S := by
  simp only [listToFinsetFin, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, hsome⟩
    split_ifs at hsome with hlt
    simp only [Option.some.injEq] at hsome
    have : w = v.1 := congrArg Fin.val hsome
    exact this ▸ hw
  · intro hv
    exact ⟨v.1, hv, by simp [v.2]⟩

theorem card_listToFinsetFin {N : ℕ} {S : List ℕ} (hp : S.Pairwise (· < ·))
    (hbd : ∀ v ∈ S, v < N) :
    (listToFinsetFin N S).card = S.length := by
  have hnd : S.Nodup := hp.imp ne_of_lt
  have hbij : (listToFinsetFin N S).image Fin.val = S.toFinset := by
    ext x
    simp only [Finset.mem_image, mem_listToFinsetFin_iff, List.mem_toFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx; exact ⟨⟨x, hbd x hx⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, List.toFinset_card_of_nodup hnd]

variable {R : Type*} [CommRing R]

/-- Clause literal factor `(y_j - x_j)^3` if `a = true` (complemented) and `y_j^2` if `a = false`
(`ETCSP.tex:18`). -/
noncomputable def etSupLitFactor (n σ : ℕ) (j : Fin n) (a : Bool) :
    MvPolynomial (Fin (2 * n + (σ - 5))) R :=
  if a then (X (etSupIdxY n σ j) - X (etSupIdxX n σ j)) ^ 3
  else X (etSupIdxY n σ j) ^ 2

theorem etSupLitFactor_eq (n σ : ℕ) (j : Fin n) (a : Bool) :
    etSupLitFactor (R := R) n σ j a =
      if a then (X (etSupIdxY n σ j) - X (etSupIdxX n σ j)) ^ 3
      else X (etSupIdxY n σ j) ^ 2 := by rfl

/-- Clause gadget $R_k = (\prod_{j \in C_k} (y_j - a_{k,j} x_j)^{2 + a_{k,j}}) \cdot
(z_1 \cdots z_{\sigma - 5})$ (`ETCSP.tex:18`). -/
noncomputable def etSupR (n σ : ℕ) (c : Norm3Clause) (hc : c.WellFormed n) :
    MvPolynomial (Fin (2 * n + (σ - 5))) R :=
  let j₁ : Fin n := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
  let j₂ : Fin n := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
  let j₃ : Fin n := ⟨c.l3.1, hc.2.2⟩
  (etSupLitFactor n σ j₁ c.l1.2 * etSupLitFactor n σ j₂ c.l2.2 *
    etSupLitFactor n σ j₃ c.l3.2) *
  (∏ t : Fin (σ - 5), X (etSupIdxZ n σ t))

theorem etSupR_eq (n σ : ℕ) (c : Norm3Clause) (hc : c.WellFormed n) :
    etSupR (R := R) n σ c hc =
      (etSupLitFactor n σ ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩ c.l1.2 *
       etSupLitFactor n σ ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩ c.l2.2 *
       etSupLitFactor n σ ⟨c.l3.1, hc.2.2⟩ c.l3.2) *
      (∏ t : Fin (σ - 5), X (etSupIdxZ n σ t)) := by rfl

/-- Single $P \sqcup Q$ monomial $\prod_{v \in S} w_v^d$ (`ETCSP.tex:11, 14-15`). -/
noncomputable def etSupPQTerm (n σ : ℕ) (S : List ℕ) (d : ℕ) :
    MvPolynomial (Fin (2 * n + (σ - 5))) R :=
  ∏ v ∈ listToFinsetFin (2 * n + (σ - 5)) S, X v ^ d

theorem etSupPQTerm_eq (n σ : ℕ) (S : List ℕ) (d : ℕ) :
    etSupPQTerm (R := R) n σ S d =
      ∏ v ∈ listToFinsetFin (2 * n + (σ - 5)) S, X v ^ d := by rfl

/-- Full $\mathrm{ETsupport}$ reduction polynomial $f(\vecw)$ (`ETCSP.tex:20`). -/
noncomputable def etSupPoly (p σ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    MvPolynomial (Fin (2 * ψ.numVars + (σ - 5))) R :=
  (∑ t : Fin (etSupPQSets ψ.numVars σ).length,
    etSupPQTerm ψ.numVars σ ((etSupPQSets ψ.numVars σ)[t.1]'t.2) (etSupDeg p σ t.1)) +
  (∑ k : Fin ψ.clauses.length,
    etSupR ψ.numVars σ (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))

theorem etSupPoly_eq (p σ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    etSupPoly (R := R) p σ ψ hψ =
      (∑ t : Fin (etSupPQSets ψ.numVars σ).length,
        etSupPQTerm ψ.numVars σ ((etSupPQSets ψ.numVars σ)[t.1]'t.2) (etSupDeg p σ t.1)) +
      (∑ k : Fin ψ.clauses.length,
        etSupR ψ.numVars σ (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2))) := by rfl

theorem etSupPQTerm_eq_monomial (n σ : ℕ) (S : List ℕ) (d : ℕ) :
    etSupPQTerm (R := R) n σ S d =
      monomial (∑ v ∈ listToFinsetFin (2 * n + (σ - 5)) S, Finsupp.single v d) 1 := by
  rw [etSupPQTerm_eq]
  induction listToFinsetFin (2 * n + (σ - 5)) S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

theorem etSupPQTerm_isHomogeneous {n σ : ℕ} {S : List ℕ} (hp : S.Pairwise (· < ·))
    (hbd : ∀ v ∈ S, v < 2 * n + (σ - 5)) (d : ℕ) :
    (etSupPQTerm (R := R) n σ S d).IsHomogeneous (S.length * d) := by
  rw [etSupPQTerm_eq, ← card_listToFinsetFin hp hbd]
  have hsum : (listToFinsetFin (2 * n + (σ - 5)) S).card * d =
      ∑ _v ∈ listToFinsetFin (2 * n + (σ - 5)) S, d := by simp
  rw [hsum]
  exact MvPolynomial.IsHomogeneous.prod _ _ _ fun v _ => by
    simpa [mul_one] using (MvPolynomial.isHomogeneous_X R v).pow d

theorem etSupLitFactor_totalDegree_le (n σ : ℕ) (j : Fin n) (a : Bool) :
    (etSupLitFactor (R := R) n σ j a).totalDegree ≤ 2 + if a then 1 else 0 := by
  rw [etSupLitFactor_eq]
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have h1 := MvPolynomial.totalDegree_pow
      (X (etSupIdxY n σ j) : MvPolynomial (Fin (2 * n + (σ - 5))) R) 2
    have h2 := totalDegree_X_le_one (R := R) (etSupIdxY n σ j)
    nlinarith
  · simp only [↓reduceIte]
    have h1 := MvPolynomial.totalDegree_pow
      (X (etSupIdxY n σ j) - X (etSupIdxX n σ j) : MvPolynomial (Fin (2 * n + (σ - 5))) R) 3
    have hsub : (X (etSupIdxY n σ j) - X (etSupIdxX n σ j) :
        MvPolynomial (Fin (2 * n + (σ - 5))) R).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one _)
          (by rw [MvPolynomial.totalDegree_neg]; exact totalDegree_X_le_one _))
    nlinarith

theorem etSupR_totalDegree_le {n σ : ℕ} (hσ : 5 ≤ σ) (c : Norm3Clause) (hc : c.WellFormed n) :
    (etSupR (R := R) n σ c hc).totalDegree ≤ σ + 4 := by
  rw [etSupR_eq]
  have h1 := etSupLitFactor_totalDegree_le (R := R) n σ
    ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩ c.l1.2
  have h2 := etSupLitFactor_totalDegree_le (R := R) n σ
    ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩ c.l2.2
  have h3 := etSupLitFactor_totalDegree_le (R := R) n σ ⟨c.l3.1, hc.2.2⟩ c.l3.2
  have hZ : (∏ t : Fin (σ - 5), (X (etSupIdxZ n σ t) :
      MvPolynomial (Fin (2 * n + (σ - 5))) R)).totalDegree ≤ σ - 5 := by
    have hle := MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset (Fin (σ - 5)))
      (fun t => (X (etSupIdxZ n σ t) : MvPolynomial (Fin (2 * n + (σ - 5))) R))
    refine hle.trans ?_
    calc ∑ t : Fin (σ - 5), (X (etSupIdxZ n σ t) :
            MvPolynomial (Fin (2 * n + (σ - 5))) R).totalDegree
        ≤ ∑ _t : Fin (σ - 5), 1 := Finset.sum_le_sum fun t _ => totalDegree_X_le_one _
      _ = σ - 5 := by simp
  have hm := (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add
      ((MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add
          ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)) h3)) hZ)
  have h1le : (2 + if c.l1.2 then 1 else 0) ≤ 3 := by cases c.l1.2 <;> decide
  have h2le : (2 + if c.l2.2 then 1 else 0) ≤ 3 := by cases c.l2.2 <;> decide
  have h3le : (2 + if c.l3.2 then 1 else 0) ≤ 3 := by cases c.l3.2 <;> decide
  omega

end ETSupportDefs

/-! ### Structured clause separation and exact support computation -/

/-- Pointwise evaluation of a finite sum of `ℕ`-valued `Finsupp`s. -/
theorem finsupp_sum_apply {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (w : α) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

section ETSupportStructured

variable {F : Type*} [Field F]

/-- Every monomial in `(C β * X v + C γ * X u) ^ d` (`v ≠ u`) has `{v, u}`-sum-degree `d` and
uses only variables in `{v, u}`. -/
private theorem structured_lit_monomial_props {N : ℕ} {v u : Fin N} (hvu : v ≠ u)
    (β γ : F) (d : ℕ) {mon : Fin N →₀ ℕ}
    (hmon : mon ∈ ((C β * X v + C γ * X u : MvPolynomial (Fin N) F) ^ d).support) :
    mon v + mon u = d ∧ ∀ w : Fin N, w ≠ v → w ≠ u → mon w = 0 := by
  have hhom : ((C β * X v + C γ * X u : MvPolynomial (Fin N) F) ^ d).IsHomogeneous d := by
    have hv1 : (C β * X v : MvPolynomial (Fin N) F).IsHomogeneous 1 := by
      simpa [zero_add] using (isHomogeneous_C _ β).mul (isHomogeneous_X F v)
    have hu1 : (C γ * X u : MvPolynomial (Fin N) F).IsHomogeneous 1 := by
      simpa [zero_add] using (isHomogeneous_C _ γ).mul (isHomogeneous_X F u)
    simpa [mul_one] using (hv1.add hu1).pow d
  have hvars : ((C β * X v + C γ * X u : MvPolynomial (Fin N) F) ^ d).vars ⊆ {v, u} := by
    intro w hw
    have h1 := MvPolynomial.vars_pow _ _ hw
    rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ h1) with hv | hu
    · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hv) with hC | hX
      · simp at hC
      · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hX
        simp [hX]
    · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hu) with hC | hX
      · simp at hC
      · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hX
        simp [hX]
  have hzero : ∀ w : Fin N, w ≠ v → w ≠ u → mon w = 0 := by
    intro w hwv hwu
    by_contra hne
    have hw : w ∈ ((C β * X v + C γ * X u : MvPolynomial (Fin N) F) ^ d).vars :=
      (MvPolynomial.mem_vars_iff_mem_support w).2 ⟨mon, hmon, Finsupp.mem_support_iff.2 hne⟩
    have := hvars hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hwv rfl
    · exact hwu rfl
  refine ⟨?_, hzero⟩
  have hwt : Finsupp.weight 1 mon = d := hhom (MvPolynomial.mem_support_iff.1 hmon)
  have hdeg : ∑ w ∈ mon.support, mon w = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hwt
  have hsub : mon.support ⊆ ({v, u} : Finset (Fin N)) := by
    intro w hw
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact Finsupp.mem_support_iff.1 hw (hzero w hnot.1 hnot.2)
  rw [Finset.sum_subset hsub (fun w _ hwn => Finsupp.notMem_support_iff.1 hwn),
    Finset.sum_pair hvu] at hdeg
  exact hdeg

/-- Support of `(C β * X v + C γ * X u) ^ d` (`v ≠ u`, `β ≠ 0`, `d ∈ {2, 3}`, `char F ≠ 2, 3`):
equals `1` if `γ = 0`, and `2` if `γ ≠ 0`. -/
theorem structured_lit_polySupport [DecidableEq F] {N : ℕ} {v u : Fin N} (hvu : v ≠ u)
    {β γ : F} (hβ : β ≠ 0) {d : ℕ} (hd : d = 2 ∨ d = 3)
    (hchar2 : (2 : F) ≠ 0) (hchar3 : (3 : F) ≠ 0) :
    polySupport ((C β * X v + C γ * X u : MvPolynomial (Fin N) F) ^ d) =
      if γ = 0 then 1 else 2 := by
  classical
  have hvars_sub : ((C β * X v + C γ * X u : MvPolynomial (Fin N) F) ^ d).vars ⊆ {v, u} := by
    intro w hw
    rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ (MvPolynomial.vars_pow _ _ hw))
      with hv | hu
    · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hv) with hC | hX
      · simp at hC
      · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hX; simp [hX]
    · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hu) with hC | hX
      · simp at hC
      · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hX; simp [hX]
  by_cases hγ : γ = 0
  · subst hγ
    simp only [map_zero, zero_mul, add_zero, ↓reduceIte, mul_pow, ← map_pow,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    have hne : β ^ d ≠ 0 := pow_ne_zero d hβ
    have hd_ne : d ≠ 0 := by rcases hd with rfl | rfl <;> omega
    have hsupp_v : (Finsupp.single v d).support = {v} := by
      ext w; simp [hd_ne]
    rw [polySupport_eq_sup, MvPolynomial.support_monomial]
    simp only [hne, ↓reduceIte, Finset.sup_singleton, monomialSupport_eq_card_support,
      hsupp_v, Finset.card_singleton]
  · simp only [hγ, ↓reduceIte]
    apply le_antisymm
    · rw [polySupport_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      rw [monomialSupport_eq_card_support]
      have hsub : m.support ⊆ ({v, u} : Finset (Fin N)) := by
        intro w hw
        exact hvars_sub ((MvPolynomial.mem_vars_iff_mem_support w).2 ⟨m, hm, hw⟩)
      calc m.support.card ≤ ({v, u} : Finset (Fin N)).card := Finset.card_le_card hsub
        _ = 2 := Finset.card_pair hvu
    · -- Witness the cross monomial `v^(d-1) * u^1` which has support `{v, u}` of card 2!
      let mStar : Fin N →₀ ℕ := Finsupp.single v (d - 1) + Finsupp.single u 1
      have hcoeff : ((C β * X v + C γ * X u : MvPolynomial (Fin N) F) ^ d).coeff mStar ≠ 0 := by
        rw [add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single (d - 1)]
        · have hsub1 : d - (d - 1) = 1 := by rcases hd with rfl | rfl <;> omega
          rw [hsub1, pow_one, mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
            mul_one, MvPolynomial.monomial_mul_monomial, ← map_natCast C, mul_comm _ (C _),
            MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
          simp only [mStar, ↓reduceIte]
          have hch : ((d.choose (d - 1) : ℕ) : F) ≠ 0 := by
            rcases hd with rfl | rfl
            · simpa using hchar2
            · simpa using hchar3
          exact mul_ne_zero hch (mul_ne_zero (pow_ne_zero _ hβ) hγ)
        · intro k hk hkne
          rw [mul_pow, mul_pow, ← map_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
            MvPolynomial.C_mul_monomial, mul_one, mul_one, MvPolynomial.monomial_mul_monomial,
            ← map_natCast C, mul_comm _ (C _), MvPolynomial.C_mul_monomial,
            MvPolynomial.coeff_monomial]
          have hne_m : Finsupp.single v k + Finsupp.single u (d - k) ≠ mStar := by
            intro heq
            have := congrArg (fun f : Fin N →₀ ℕ => f v) heq
            simp only [mStar, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hvu, add_zero] at this
            exact hkne this
          simp only [hne_m, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_range.2 (by rcases hd with rfl | rfl <;> omega)) hnot
      have hm_supp : mStar ∈ ((C β * X v + C γ * X u : MvPolynomial (Fin N) F) ^ d).support :=
        MvPolynomial.mem_support_iff.2 hcoeff
      have hcard2 : monomialSupport mStar = 2 := by
        rw [monomialSupport_eq_card_support]
        have hsupp_eq : mStar.support = {v, u} := by
          ext w
          simp only [mStar, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hwv : w = v
          · subst hwv; rcases hd with rfl | rfl <;> simp [hvu]
          · by_cases hwu : w = u
            · subst hwu; simp [hwv]
            · simp [hwv, hwu, Ne.symm hwv, Ne.symm hwu]
        rw [hsupp_eq, Finset.card_pair hvu]
      exact hcard2 ▸ monomialSupport_le_polySupport hm_supp

/-- **Generalized clause separation (Observation 5.1 & Proposition 5.2, `Appendix.tex:532-540`)**:
under any structured invertible transform `A` mapping `x_i ↦ α_i X_{vx_i}`,
`z_t ↦ δ_t X_{vz_t}`, `y_i ↦ β_i X_{vy_i} + γ_i X_{vx_i}` onto pairwise disjoint variables,
distinct well-formed clauses `c₁ ≠ c₂` produce disjoint supports in `linearSubst A (etSupR ...)`. -/
theorem etSupR_disjoint_support_of_structured {n σ : ℕ}
    {A : Matrix (Fin (2 * n + (σ - 5))) (Fin (2 * n + (σ - 5))) F}
    {vx vy : Fin n → Fin (2 * n + (σ - 5))}
    {vz : Fin (σ - 5) → Fin (2 * n + (σ - 5))}
    {α β γ : Fin n → F} {δ : Fin (σ - 5) → F}
    (hvx_inj : Function.Injective vx) (hvy_inj : Function.Injective vy)
    (hvxy : ∀ i j, vy i ≠ vx j)
    (hvx_z : ∀ i t, vx i ≠ vz t) (hvy_z : ∀ i t, vy i ≠ vz t)
    (hAx : ∀ i, linearSubst A (X (etSupIdxX n σ i)) = C (α i) * X (vx i))
    (hAy : ∀ i, linearSubst A (X (etSupIdxY n σ i)) = C (β i) * X (vy i) + C (γ i) * X (vx i))
    (hAz : ∀ t, linearSubst A (X (etSupIdxZ n σ t)) = C (δ t) * X (vz t))
    {c₁ c₂ : Norm3Clause} (hc₁ : c₁.WellFormed n) (hc₂ : c₂.WellFormed n) (hne : c₁ ≠ c₂) :
    Disjoint (linearSubst A (etSupR (R := F) n σ c₁ hc₁)).support
      (linearSubst A (etSupR (R := F) n σ c₂ hc₂)).support := by
  classical
  have hinv : ∀ (c : Norm3Clause) (hc : c.WellFormed n)
      (mon : Fin (2 * n + (σ - 5)) →₀ ℕ),
      mon ∈ (linearSubst A (etSupR (R := F) n σ c hc)).support →
      ∀ j : Fin n,
        mon (vy j) + mon (vx j) =
          if j.1 = c.l1.1 then 2 + if c.l1.2 then 1 else 0
          else if j.1 = c.l2.1 then 2 + if c.l2.2 then 1 else 0
          else if j.1 = c.l3.1 then 2 + if c.l3.2 then 1 else 0
          else 0 := by
    intro c hc mon hmon j
    let j₁ : Fin n := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
    let j₂ : Fin n := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
    let j₃ : Fin n := ⟨c.l3.1, hc.2.2⟩
    have hlit_act : ∀ (i : Fin n) (a : Bool),
        linearSubst A (etSupLitFactor (R := F) n σ i a) =
          (C (β i) * X (vy i) + C (if a then γ i - α i else γ i) * X (vx i)) ^
            (2 + if a then 1 else 0) := by
      intro i a
      rw [etSupLitFactor_eq]
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, map_pow, hAy i]
      · simp only [↓reduceIte, map_pow, map_sub, hAy i, hAx i, map_sub]
        congr 1; ring
    have hZ_act : ∀ (mZ : Fin (2 * n + (σ - 5)) →₀ ℕ),
        mZ ∈ (linearSubst A (∏ t : Fin (σ - 5), (X (etSupIdxZ n σ t) :
          MvPolynomial (Fin (2 * n + (σ - 5))) F))).support →
        mZ (vy j) = 0 ∧ mZ (vx j) = 0 := by
      intro mZ hmZ
      rw [map_prod] at hmZ
      have hsub : (∏ t : Fin (σ - 5), linearSubst A (X (etSupIdxZ n σ t))).vars ⊆
          Finset.univ.image vz := by
        intro w hw
        have h1 : ∀ s : Finset (Fin (σ - 5)),
            (∏ t ∈ s, linearSubst A (X (etSupIdxZ n σ t))).vars ⊆ s.image vz := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            intro z hz
            rw [Finset.prod_insert ha] at hz
            rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hz) with hA | hS
            · rw [hAz a] at hA
              rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hA) with hC | hX
              · simp at hC
              · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hX
                exact Finset.mem_image.2 ⟨a, Finset.mem_insert_self _ _, hX.symm⟩
            · exact Finset.image_subset_image (Finset.subset_insert a s) (ih hS)
        exact h1 Finset.univ hw
      constructor <;>
      · by_contra hne0
        have hw := hsub ((MvPolynomial.mem_vars_iff_mem_support _).2
          ⟨mZ, hmZ, Finsupp.mem_support_iff.2 hne0⟩)
        obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hw
        first | exact hvy_z j t ht.symm | exact hvx_z j t ht.symm
    rw [etSupR_eq, map_mul, map_mul, map_mul] at hmon
    obtain ⟨mL, hmL, mZ, hmZ, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hmon)
    obtain ⟨m12, hm12, m3, hm3, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hmL)
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hm12)
    rw [hlit_act j₁ c.l1.2] at hm1
    rw [hlit_act j₂ c.l2.2] at hm2
    rw [hlit_act j₃ c.l3.2] at hm3
    have hp1 := structured_lit_monomial_props (hvxy j₁ j₁) _ _ _ hm1
    have hp2 := structured_lit_monomial_props (hvxy j₂ j₂) _ _ _ hm2
    have hp3 := structured_lit_monomial_props (hvxy j₃ j₃) _ _ _ hm3
    have hpZ := hZ_act mZ hmZ
    have hterm : ∀ (i : Fin n) (a : Bool) (m : Fin (2 * n + (σ - 5)) →₀ ℕ),
        (m (vy i) + m (vx i) = 2 + if a then 1 else 0) →
        (∀ w, w ≠ vy i → w ≠ vx i → m w = 0) →
        m (vy j) + m (vx j) = if j.1 = i.1 then 2 + if a then 1 else 0 else 0 := by
      intro i a m hsum h0
      by_cases hji : j.1 = i.1
      · have hjeq : j = i := Fin.ext hji
        subst hjeq; simp [hsum]
      · have hne' : j ≠ i := fun h => hji (congrArg Fin.val h)
        simp only [hji, ↓reduceIte]
        rw [h0 (vy j) (hvy_inj.ne hne') (hvxy j i),
          h0 (vx j) (hvxy i j).symm (hvx_inj.ne hne'), add_zero]
    have ht1 := hterm j₁ c.l1.2 m1 hp1.1 hp1.2
    have ht2 := hterm j₂ c.l2.2 m2 hp2.1 hp2.2
    have ht3 := hterm j₃ c.l3.2 m3 hp3.1 hp3.2
    have hsum_tot : (m1 + m2 + m3 + mZ) (vy j) + (m1 + m2 + m3 + mZ) (vx j) =
        (m1 (vy j) + m1 (vx j)) + (m2 (vy j) + m2 (vx j)) + (m3 (vy j) + m3 (vx j)) := by
      simp only [Finsupp.add_apply, hpZ.1, hpZ.2, add_zero]; ring
    rw [hsum_tot, ht1, ht2, ht3]
    dsimp only [j₁, j₂, j₃]
    have h12 : c.l1.1 ≠ c.l2.1 := ne_of_lt hc.1
    have h13 : c.l1.1 ≠ c.l3.1 := ne_of_lt (lt_trans hc.1 hc.2.1)
    have h23 : c.l2.1 ≠ c.l3.1 := ne_of_lt hc.2.1
    split_ifs <;> omega
  rw [Finset.disjoint_left]
  intro mon h1 h2
  have hEq := fun j : Fin n => (hinv c₁ hc₁ mon h1 j).symm.trans (hinv c₂ hc₂ mon h2 j)
  have hmem_iff : ∀ (c : Norm3Clause) (hc : c.WellFormed n) (j : Fin n),
      (if j.1 = c.l1.1 then 2 + if c.l1.2 then 1 else 0
       else if j.1 = c.l2.1 then 2 + if c.l2.2 then 1 else 0
       else if j.1 = c.l3.1 then 2 + if c.l3.2 then 1 else 0
       else 0) ≠ 0 ↔ j.1 = c.l1.1 ∨ j.1 = c.l2.1 ∨ j.1 = c.l3.1 := by
    intro c _ j; split_ifs <;> simp_all
  have hsub1 : ∀ v ∈ ({c₁.l1.1, c₁.l2.1, c₁.l3.1} : Finset ℕ),
      v ∈ ({c₂.l1.1, c₂.l2.1, c₂.l3.1} : Finset ℕ) := by
    intro v hv
    have hv_lt : v < n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact lt_trans hc₁.1 (lt_trans hc₁.2.1 hc₁.2.2)
      · exact lt_trans hc₁.2.1 hc₁.2.2
      · exact hc₁.2.2
    have hnz1 : _ ≠ 0 := (hmem_iff c₁ hc₁ ⟨v, hv_lt⟩).2 (by simpa using hv)
    have hnz2 : _ ≠ 0 := (hEq ⟨v, hv_lt⟩) ▸ hnz1
    simpa using (hmem_iff c₂ hc₂ ⟨v, hv_lt⟩).1 hnz2
  have hsub2 : ∀ v ∈ ({c₂.l1.1, c₂.l2.1, c₂.l3.1} : Finset ℕ),
      v ∈ ({c₁.l1.1, c₁.l2.1, c₁.l3.1} : Finset ℕ) := by
    intro v hv
    have hv_lt : v < n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact lt_trans hc₂.1 (lt_trans hc₂.2.1 hc₂.2.2)
      · exact lt_trans hc₂.2.1 hc₂.2.2
      · exact hc₂.2.2
    have hnz2 : _ ≠ 0 := (hmem_iff c₂ hc₂ ⟨v, hv_lt⟩).2 (by simpa using hv)
    have hnz1 : _ ≠ 0 := (hEq ⟨v, hv_lt⟩).symm ▸ hnz2
    simpa using (hmem_iff c₁ hc₁ ⟨v, hv_lt⟩).1 hnz1
  have h1 : c₁.l1.1 = c₂.l1.1 ∧ c₁.l2.1 = c₂.l2.1 ∧ c₁.l3.1 = c₂.l3.1 := by
    have ha1 := hsub1 c₁.l1.1 (by simp)
    have ha2 := hsub1 c₁.l2.1 (by simp)
    have ha3 := hsub1 c₁.l3.1 (by simp)
    have hb1 := hsub2 c₂.l1.1 (by simp)
    have hb2 := hsub2 c₂.l2.1 (by simp)
    have hb3 := hsub2 c₂.l3.1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 ha3 hb1 hb2 hb3
    have := hc₁.1; have := hc₁.2.1; have := hc₂.1; have := hc₂.2.1
    omega
  have hb1 : c₁.l1.2 = c₂.l1.2 := by
    have h := hEq ⟨c₁.l1.1, lt_trans hc₁.1 (lt_trans hc₁.2.1 hc₁.2.2)⟩
    dsimp only at h
    simp only [h1.1, ↓reduceIte] at h
    cases h1b : c₁.l1.2 <;> cases h2b : c₂.l1.2 <;> simp [h1b, h2b] at h ⊢
  have hb2 : c₁.l2.2 = c₂.l2.2 := by
    have h := hEq ⟨c₁.l2.1, lt_trans hc₁.2.1 hc₁.2.2⟩
    dsimp only at h
    have hne1 : c₂.l2.1 ≠ c₁.l1.1 := h1.2.1 ▸ ne_of_gt hc₁.1
    have hne2 : c₂.l2.1 ≠ c₂.l1.1 := ne_of_gt hc₂.1
    simp only [h1.2.1, hne1, hne2, ↓reduceIte] at h
    cases h1b : c₁.l2.2 <;> cases h2b : c₂.l2.2 <;> simp [h1b, h2b] at h ⊢
  have hb3 : c₁.l3.2 = c₂.l3.2 := by
    have h := hEq ⟨c₁.l3.1, hc₁.2.2⟩
    dsimp only at h
    have hne1 : c₂.l3.1 ≠ c₁.l1.1 := h1.2.2 ▸ ne_of_gt (lt_trans hc₁.1 hc₁.2.1)
    have hne2 : c₂.l3.1 ≠ c₁.l2.1 := h1.2.2 ▸ ne_of_gt hc₁.2.1
    have hne1' : c₂.l3.1 ≠ c₂.l1.1 := ne_of_gt (lt_trans hc₂.1 hc₂.2.1)
    have hne2' : c₂.l3.1 ≠ c₂.l2.1 := ne_of_gt hc₂.2.1
    simp only [h1.2.2, hne1, hne2, hne1', hne2', ↓reduceIte] at h
    cases h1b : c₁.l3.2 <;> cases h2b : c₂.l3.2 <;> simp [h1b, h2b] at h ⊢
  exact hne (Norm3Clause.ext (Prod.ext h1.1 hb1) (Prod.ext h1.2.1 hb2) (Prod.ext h1.2.2 hb3))

/-- Exact support of a structured image of `etSupR`: sum of the supports of its 3 literal factors
plus `σ - 5`. -/
theorem polySupport_structured_etSupR [DecidableEq F] {n σ : ℕ}
    {A : Matrix (Fin (2 * n + (σ - 5))) (Fin (2 * n + (σ - 5))) F}
    {vx vy : Fin n → Fin (2 * n + (σ - 5))}
    {vz : Fin (σ - 5) → Fin (2 * n + (σ - 5))}
    {α β γ : Fin n → F} {δ : Fin (σ - 5) → F}
    (hvx_inj : Function.Injective vx) (hvy_inj : Function.Injective vy)
    (hvz_inj : Function.Injective vz)
    (hvxy : ∀ i j, vy i ≠ vx j)
    (hvx_z : ∀ i t, vx i ≠ vz t) (hvy_z : ∀ i t, vy i ≠ vz t)
    (hβ : ∀ i, β i ≠ 0) (hδ : ∀ t, δ t ≠ 0)
    (hAx : ∀ i, linearSubst A (X (etSupIdxX n σ i)) = C (α i) * X (vx i))
    (hAy : ∀ i, linearSubst A (X (etSupIdxY n σ i)) = C (β i) * X (vy i) + C (γ i) * X (vx i))
    (hAz : ∀ t, linearSubst A (X (etSupIdxZ n σ t)) = C (δ t) * X (vz t))
    (hchar2 : (2 : F) ≠ 0) (hchar3 : (3 : F) ≠ 0)
    {c : Norm3Clause} (hc : c.WellFormed n) :
    polySupport (linearSubst A (etSupR (R := F) n σ c hc)) =
      (if (if c.l1.2 then γ ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩ -
            α ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
          else γ ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩) = 0 then 1 else 2) +
      (if (if c.l2.2 then γ ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩ -
            α ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
          else γ ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩) = 0 then 1 else 2) +
      (if (if c.l3.2 then γ ⟨c.l3.1, hc.2.2⟩ - α ⟨c.l3.1, hc.2.2⟩
          else γ ⟨c.l3.1, hc.2.2⟩) = 0 then 1 else 2) + (σ - 5) := by
  classical
  let j₁ : Fin n := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
  let j₂ : Fin n := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
  let j₃ : Fin n := ⟨c.l3.1, hc.2.2⟩
  have hj12 : j₁ ≠ j₂ := fun h => ne_of_lt hc.1 (congrArg Fin.val h)
  have hj13 : j₁ ≠ j₃ := fun h => ne_of_lt (lt_trans hc.1 hc.2.1) (congrArg Fin.val h)
  have hj23 : j₂ ≠ j₃ := fun h => ne_of_lt hc.2.1 (congrArg Fin.val h)
  have hlit_act : ∀ (i : Fin n) (a : Bool),
      linearSubst A (etSupLitFactor (R := F) n σ i a) =
        (C (β i) * X (vy i) + C (if a then γ i - α i else γ i) * X (vx i)) ^
          (2 + if a then 1 else 0) := by
    intro i a; rw [etSupLitFactor_eq]; cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, map_pow, hAy i]
    · simp only [↓reduceIte, map_pow, map_sub, hAy i, hAx i, map_sub]; congr 1; ring
  have hlit_vars : ∀ (i : Fin n) (a : Bool),
      (linearSubst A (etSupLitFactor (R := F) n σ i a)).vars ⊆ {vy i, vx i} := by
    intro i a w hw
    rw [hlit_act i a] at hw
    rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ (MvPolynomial.vars_pow _ _ hw))
      with hv | hu
    · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hv) with hC | hX
      · simp at hC
      · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hX; simp [hX]
    · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hu) with hC | hX
      · simp at hC
      · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hX; simp [hX]
  have hlit_sp : ∀ (i : Fin n) (a : Bool),
      polySupport (linearSubst A (etSupLitFactor (R := F) n σ i a)) =
        if (if a then γ i - α i else γ i) = 0 then 1 else 2 := by
    intro i a; rw [hlit_act i a]
    exact structured_lit_polySupport (hvxy i i) (hβ i) (by cases a <;> decide) hchar2 hchar3
  have hZ_eq : linearSubst A (∏ t : Fin (σ - 5), (X (etSupIdxZ n σ t) :
      MvPolynomial (Fin (2 * n + (σ - 5))) F)) =
      monomial (∑ t : Fin (σ - 5), Finsupp.single (vz t) 1) (∏ t : Fin (σ - 5), δ t) := by
    rw [map_prod]
    have hgen : ∀ s : Finset (Fin (σ - 5)),
        (∏ t ∈ s, linearSubst A (X (etSupIdxZ n σ t))) =
          monomial (∑ t ∈ s, Finsupp.single (vz t) 1) (∏ t ∈ s, δ t) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih, hAz a,
          MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial]
    exact hgen Finset.univ
  have hZ_ne : (∏ t : Fin (σ - 5), δ t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hδ t
  have hZ_vars : (linearSubst A (∏ t : Fin (σ - 5), (X (etSupIdxZ n σ t) :
      MvPolynomial (Fin (2 * n + (σ - 5))) F))).vars ⊆ Finset.univ.image vz := by
    rw [hZ_eq]
    intro w hw
    obtain ⟨m, hm, hwm⟩ := (MvPolynomial.mem_vars_iff_mem_support w).1 hw
    have hm_eq := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
    subst hm_eq
    by_contra hnot
    have hz : (∑ t : Fin (σ - 5), Finsupp.single (vz t) 1) w = 0 := by
      rw [finsupp_sum_apply]
      refine Finset.sum_eq_zero fun t _ => Finsupp.single_eq_of_ne ?_
      intro heq; exact hnot (Finset.mem_image.2 ⟨t, Finset.mem_univ _, heq.symm⟩)
    exact Finsupp.mem_support_iff.1 hwm hz
  have hZ_supp : polySupport (linearSubst A (∏ t : Fin (σ - 5), (X (etSupIdxZ n σ t) :
      MvPolynomial (Fin (2 * n + (σ - 5))) F))) = σ - 5 := by
    rw [hZ_eq, polySupport_eq_sup, MvPolynomial.support_monomial]
    simp only [hZ_ne, ↓reduceIte, Finset.sup_singleton, monomialSupport_eq_card_support]
    have hsupp_eq : (∑ t : Fin (σ - 5), Finsupp.single (vz t) 1).support =
      Finset.univ.image vz := by
      ext w
      simp only [Finsupp.mem_support_iff, finsupp_sum_apply, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hne
        by_contra hnot; push Not at hnot
        exact hne (Finset.sum_eq_zero fun t _ => Finsupp.single_eq_of_ne (hnot t).symm)
      · rintro ⟨t, rfl⟩
        have hpos : 1 ≤ ∑ s : Fin (σ - 5), Finsupp.single (vz s) 1 (vz t) := by
          calc 1 = Finsupp.single (vz t) 1 (vz t) := (Finsupp.single_eq_same).symm
            _ ≤ _ := Finset.single_le_sum (f := fun s : Fin (σ - 5) =>
                Finsupp.single (vz s) 1 (vz t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        exact Nat.ne_of_gt hpos
    rw [hsupp_eq, Finset.card_image_of_injective _ hvz_inj, Finset.card_fin]
  have hdisj_pair : ∀ i j : Fin n, i ≠ j →
      Disjoint ({vy i, vx i} : Finset (Fin (2 * n + (σ - 5)))) {vy j, vx j} := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hij (hvy_inj h)
    · exact hvxy i j h
    · exact hvxy j i h.symm
    · exact hij (hvx_inj h)
  have hd12 : Disjoint (linearSubst A (etSupLitFactor (R := F) n σ j₁ c.l1.2)).vars
      (linearSubst A (etSupLitFactor (R := F) n σ j₂ c.l2.2)).vars :=
    Disjoint.mono (hlit_vars j₁ c.l1.2) (hlit_vars j₂ c.l2.2) (hdisj_pair j₁ j₂ hj12)
  have hd12_3 : Disjoint
      (linearSubst A (etSupLitFactor (R := F) n σ j₁ c.l1.2) *
        linearSubst A (etSupLitFactor (R := F) n σ j₂ c.l2.2)).vars
      (linearSubst A (etSupLitFactor (R := F) n σ j₃ c.l3.2)).vars :=
    Disjoint.mono ((MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset_union (hlit_vars j₁ c.l1.2) (hlit_vars j₂ c.l2.2)))
      (hlit_vars j₃ c.l3.2)
      (Finset.disjoint_union_left.2 ⟨hdisj_pair j₁ j₃ hj13, hdisj_pair j₂ j₃ hj23⟩)
  have hd_pair_Z : ∀ i : Fin n,
      Disjoint ({vy i, vx i} : Finset (Fin (2 * n + (σ - 5)))) (Finset.univ.image vz) := by
    intro i; rw [Finset.disjoint_left]; intro w hw hZ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hZ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · exact hvy_z i t h.symm
    · exact hvx_z i t h.symm
  have hdL_Z : Disjoint
      (linearSubst A (etSupLitFactor (R := F) n σ j₁ c.l1.2) *
        linearSubst A (etSupLitFactor (R := F) n σ j₂ c.l2.2) *
        linearSubst A (etSupLitFactor (R := F) n σ j₃ c.l3.2)).vars
      (linearSubst A (∏ t : Fin (σ - 5), (X (etSupIdxZ n σ t) :
        MvPolynomial (Fin (2 * n + (σ - 5))) F))).vars :=
    Disjoint.mono ((MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset_union
        ((MvPolynomial.vars_mul _ _).trans
          (Finset.union_subset_union (hlit_vars j₁ c.l1.2) (hlit_vars j₂ c.l2.2)))
        (hlit_vars j₃ c.l3.2)))
      hZ_vars
      (Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2 ⟨hd_pair_Z j₁, hd_pair_Z j₂⟩, hd_pair_Z j₃⟩)
  have hlit_ne : ∀ (i : Fin n) (a : Bool), linearSubst A (etSupLitFactor (R := F) n σ i a) ≠ 0 := by
    intro i a h0
    have hsp := hlit_sp i a
    rw [h0, polySupport_zero] at hsp
    split_ifs at hsp
  have hZ_poly_ne : linearSubst A (∏ t : Fin (σ - 5), (X (etSupIdxZ n σ t) :
      MvPolynomial (Fin (2 * n + (σ - 5))) F)) ≠ 0 := by
    rw [hZ_eq]; exact (MvPolynomial.monomial_eq_zero.not).2 hZ_ne
  rw [etSupR_eq, map_mul, map_mul, map_mul,
    polySupport_mul_of_disjoint_vars
      (mul_ne_zero (mul_ne_zero (hlit_ne j₁ c.l1.2) (hlit_ne j₂ c.l2.2)) (hlit_ne j₃ c.l3.2))
      hZ_poly_ne hdL_Z,
    polySupport_mul_of_disjoint_vars
      (mul_ne_zero (hlit_ne j₁ c.l1.2) (hlit_ne j₂ c.l2.2)) (hlit_ne j₃ c.l3.2) hd12_3,
    polySupport_mul_of_disjoint_vars (hlit_ne j₁ c.l1.2) (hlit_ne j₂ c.l2.2) hd12,
    hlit_sp j₁ c.l1.2, hlit_sp j₂ c.l2.2, hlit_sp j₃ c.l3.2, hZ_supp]

end ETSupportStructured

end Papers.arxiv_2410_12251

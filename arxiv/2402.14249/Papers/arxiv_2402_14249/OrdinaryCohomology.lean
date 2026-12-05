module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler J. Evans, Alice Fialowski, Yong Yang,
   "On the cohomology of restricted Heisenberg Lie algebras", arXiv:2402.14249,
   https://arxiv.org/abs/2402.14249, DOI: https://doi.org/10.1016/j.laa.2024.06.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SchurMultiplier.HeisenbergCohomology

import PaperLib.LinearAlgebra.Alternating.Wedge
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring

/-!
# Ordinary Cohomology of Heisenberg Lie Algebras (`arXiv:2402.14249`)

Formalization of the ordinary Heisenberg Lie algebra cohomology results used in Section 4 of
Evans--Fialowski--Yang (`arXiv:2402.14249`, Lemma 3.1 / , Santharoubane, and
Cairns--Jambor), including degree `q = 0`, characteristic-`0` and prime-characteristic
decompositions, and the Cairns--Jambor Betti-number formula in prime characteristic `p`, all
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_14249.lemma_H_deg0`,
  `Papers.arxiv_2402_14249.lemma_H_deg0_finrank`,
  `Papers.arxiv_2402_14249.lemma_H_deg1`,
  `Papers.arxiv_2402_14249.lemma_H_deg1_finrank`,
  `Papers.arxiv_2402_14249.lemma_H_deg2`,
  `Papers.arxiv_2402_14249.lemma_H_deg2_finrank`:
  characteristic-free ordinary cohomology of Heisenberg Lie algebras in degrees `q = 0, 1, 2`.
* `Papers.arxiv_2402_14249.lemma_H_charZero`,
  `Papers.arxiv_2402_14249.lemma_H_charZero_finrank`,
  `Papers.arxiv_2402_14249.lemma_H_charP_lt`,
  `Papers.arxiv_2402_14249.lemma_H_charP_lt_finrank`,
  `Papers.arxiv_2402_14249.lemma_H_charP_ge`,
  `Papers.arxiv_2402_14249.lemma_H_charP_ge_finrank_split`,
  `Papers.arxiv_2402_14249.lemma_H_charP_betti`,
  `Papers.arxiv_2402_14249.lemma_H_charP_ge_finrank`:
  Santharoubane's characteristic-`0` and Cairns--Jambor's prime-characteristic cohomology
  isomorphisms and Betti-number formulas.
* `Papers.arxiv_2402_14249.lemma_H_deg0_iso`,
  `Papers.arxiv_2402_14249.lemma_H_deg1_iso`,
  `Papers.arxiv_2402_14249.lemma_H_deg2_iso`,
  `Papers.arxiv_2402_14249.lemma_H_charZero_iso`,
  `Papers.arxiv_2402_14249.lemma_H_charP_lt_iso`,
  `Papers.arxiv_2402_14249.lemma_H_charP_ge_iso`,
  `Papers.arxiv_2402_14249.lemma_H_part1`,
  `Papers.arxiv_2402_14249.lemma_H_part2`:
  `Prop`-valued statements matching paper Lemma 3.1.
-/

public section

namespace Papers.arxiv_2402_14249

open LieAlgebra.SymplecticHeisenbergLie

/-! ### Ordinary Heisenberg Cohomology (`Lemma 3.1` / ) -/

section OrdinaryCohomology

/-- Santharoubane's cohomology isomorphism in characteristic zero for degrees `2 ≤ k + 2 ≤ m`. -/
noncomputable def lemma_H_charZero (F : Type*) [Field F] [CharZero F] {m k : ℕ}
    (hk : k + 2 ≤ m) :
    ceCohomology F m (k + 2) ≃ₗ[F]
      AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k) :=
  ceCohomologyEquivQuotOfCharZero (F := F) m hk

/-- Santharoubane's Betti-number formula in characteristic zero for degrees `2 ≤ q ≤ m`. -/
theorem lemma_H_charZero_finrank (F : Type*) [Field F] [CharZero F] {m q : ℕ}
    (hq2 : 2 ≤ q) (hqm : q ≤ m) :
    Module.finrank F (ceCohomology F m q) = (2 * m).choose q - (2 * m).choose (q - 2) :=
  finrank_ceCohomology_of_charZero (F := F) m hq2 hqm

/-- Cairns--Jambor's cohomology isomorphism in prime characteristic below the modular threshold
`k + 2 < 2 * p - 1`. -/
noncomputable def lemma_H_charP_lt (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p]
    {m k : ℕ} (hkm : k + 2 ≤ m) (hkp : k + 2 < 2 * p - 1) :
    ceCohomology F m (k + 2) ≃ₗ[F]
      AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k) :=
  ceCohomologyEquivQuotOfCharPOfLt (F := F) m p hkm hkp

/-- Cairns--Jambor's Betti-number formula in prime characteristic below the modular threshold
`2 ≤ q ≤ m` and `q < 2 * p - 1`. -/
theorem lemma_H_charP_lt_finrank (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p]
    {m q : ℕ} (hq2 : 2 ≤ q) (hqm : q ≤ m) (hqp : q < 2 * p - 1) :
    Module.finrank F (ceCohomology F m q) = (2 * m).choose q - (2 * m).choose (q - 2) :=
  finrank_ceCohomology_of_charP_of_lt (F := F) m p hq2 hqm hqp

/-- Cairns--Jambor's cohomology splitting in prime characteristic at and above the modular threshold
`2 * p - 1 ≤ k + 2 ≤ m`. -/
noncomputable def lemma_H_charP_ge (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p]
    {m k l : ℕ} (hkl : k + 1 = l + 2 * (p - 1)) (hkm : k + 2 ≤ m) :
    ceCohomology F m (k + 2) ≃ₗ[F]
      (AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k)) ×
        LinearMap.range (wedgeSympPow F m (p - 1) l) :=
  ceCohomologyEquivOfCharPOfGe (F := F) m p hkl hkm

/-- Characteristic-free identification of degree-`0` Chevalley--Eilenberg cohomology of the
Heisenberg Lie algebra for all `m ≥ 0`. -/
noncomputable def lemma_H_deg0 (F : Type*) [CommRing F] (m : ℕ) :
    ceCohomology F m 0 ≃ₗ[F] F :=
  ceCohomologyZeroEquiv F m

/-- Dimension of degree-`0` Chevalley--Eilenberg cohomology of the Heisenberg Lie algebra over any
field. -/
theorem lemma_H_deg0_finrank (F : Type*) [Field F] (m : ℕ) :
    Module.finrank F (ceCohomology F m 0) = 1 := by
  rw [(lemma_H_deg0 F m).finrank_eq, Module.finrank_self]

/-- Characteristic-free identification of first Chevalley--Eilenberg cohomology of the Heisenberg
Lie algebra for `1 ≤ m`. -/
noncomputable def lemma_H_deg1 (F : Type*) [CommRing F] {m : ℕ} (hm : 1 ≤ m) :
    ceCohomology F m 1 ≃ₗ[F] AltForm F (2 * m) 1 :=
  ceCohomologyOneEquivAltForm F m hm

/-- Dimension of first Chevalley--Eilenberg cohomology of the Heisenberg Lie algebra over any field
for `1 ≤ m`. -/
theorem lemma_H_deg1_finrank (F : Type*) [Field F] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank F (ceCohomology F m 1) = 2 * m :=
  finrank_ceCohomology_one (F := F) m hm

/-- Characteristic-free identification of second Chevalley--Eilenberg cohomology of the Heisenberg
Lie algebra for `2 ≤ m`. -/
noncomputable def lemma_H_deg2 (F : Type*) [CommRing F] {m : ℕ} (hm : 2 ≤ m) :
    ceCohomology F m 2 ≃ₗ[F] AltForm F (2 * m) 2 ⧸ LinearMap.range (wedgeSymp F m 0) :=
  ceCohomologyTwoEquivQuot F m hm

/-- Dimension of second Chevalley--Eilenberg cohomology of the Heisenberg Lie algebra over any
field for `2 ≤ m`. -/
theorem lemma_H_deg2_finrank (F : Type*) [Field F] {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank F (ceCohomology F m 2) = 2 * m ^ 2 - m - 1 :=
  finrank_ceCohomology_two (F := F) m hm

/-- Paper Lemma 3.1, degree `q = 0`: `H^0(h_m) ≃ F` over any commutative ring. -/
theorem lemma_H_deg0_iso (F : Type*) [CommRing F] (m : ℕ) :
    Nonempty (ceCohomology F m 0 ≃ₗ[F] F) :=
  ⟨lemma_H_deg0 F m⟩

/-- Paper Lemma 3.1, degree `q = 1`: `H^1(h_m) ≃ (h_m / F e_{2m+1})^*` for
`1 ≤ m`. -/
theorem lemma_H_deg1_iso (F : Type*) [CommRing F] {m : ℕ} (hm : 1 ≤ m) :
    Nonempty (ceCohomology F m 1 ≃ₗ[F] AltForm F (2 * m) 1) :=
  ⟨lemma_H_deg1 F hm⟩

/-- Paper Lemma 3.1, degree `q = 2`:
`H^2(h_m) ≃ ⋀^2(h_m / F e_{2m+1})^* / (d e_{2m+1}^*)` for `2 ≤ m`. -/
theorem lemma_H_deg2_iso (F : Type*) [CommRing F] {m : ℕ} (hm : 2 ≤ m) :
    Nonempty
      (ceCohomology F m 2 ≃ₗ[F] AltForm F (2 * m) 2 ⧸ LinearMap.range (wedgeSymp F m 0)) :=
  ⟨lemma_H_deg2 F hm⟩

/-- Paper Lemma 3.1, part (1): in characteristic zero, for `k + 2 ≤ m`,
`H^{k+2}(h_m) ≃ ⋀^{k+2}(h_m / F e_{2m+1})^* / (d e_{2m+1}^* ∧ ⋀^k(h_m / F e_{2m+1})^*)`. -/
theorem lemma_H_charZero_iso (F : Type*) [Field F] [CharZero F] {m k : ℕ} (hk : k + 2 ≤ m) :
    Nonempty (ceCohomology F m (k + 2) ≃ₗ[F]
      AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k)) :=
  ⟨lemma_H_charZero F hk⟩

/-- Paper Lemma 3.1, part (2) below threshold `q < 2 * p - 1`: in prime
characteristic `p`, for `k + 2 ≤ m` and `k + 2 < 2 * p - 1`,
`H^{k+2}(h_m) ≃ ⋀^{k+2}(h_m / F e_{2m+1})^* / (d e_{2m+1}^* ∧ ⋀^k(h_m / F e_{2m+1})^*)`. -/
theorem lemma_H_charP_lt_iso (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p] {m k : ℕ}
    (hkm : k + 2 ≤ m) (hkp : k + 2 < 2 * p - 1) :
    Nonempty (ceCohomology F m (k + 2) ≃ₗ[F]
      AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k)) :=
  ⟨lemma_H_charP_lt p F hkm hkp⟩

/-- Paper Lemma 3.1, part (2) at and above threshold `2 * p - 1 ≤ q`: in prime
characteristic `p`, for `k + 2 ≤ m` and `k + 1 = l + 2 * (p - 1)`,
`H^{k+2}(h_m)` splits into the quotient term and `(d e_{2m+1}^*)^{p-1} ∧ e_{2m+1}^* ∧ ⋀^l`. -/
theorem lemma_H_charP_ge_iso (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p]
    {m k l : ℕ} (hkl : k + 1 = l + 2 * (p - 1)) (hkm : k + 2 ≤ m) :
    Nonempty (ceCohomology F m (k + 2) ≃ₗ[F]
      (AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k)) ×
        LinearMap.range (wedgeSympPow F m (p - 1) l)) :=
  ⟨lemma_H_charP_ge p F hkl hkm⟩

/-- Paper Lemma 3.1, part (1), unified across all degrees `0 ≤ q ≤ m` in
characteristic zero. -/
theorem lemma_H_part1 (F : Type*) [Field F] [CharZero F] {m q : ℕ} (hq : q ≤ m) :
    (q = 0 → Nonempty (ceCohomology F m 0 ≃ₗ[F] F)) ∧
      (q = 1 → Nonempty (ceCohomology F m 1 ≃ₗ[F] AltForm F (2 * m) 1)) ∧
      (∀ k : ℕ, q = k + 2 →
        Nonempty (ceCohomology F m (k + 2) ≃ₗ[F]
          AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k))) :=
  ⟨fun _ ↦ lemma_H_deg0_iso F m,
   fun h1 ↦ lemma_H_deg1_iso F (by omega),
   fun k hk ↦ lemma_H_charZero_iso F (by omega)⟩

/-- Paper Lemma 3.1, part (2), unified across all degrees `0 ≤ q ≤ m` in prime
characteristic `p`. -/
theorem lemma_H_part2 (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p] {m q : ℕ}
    (hq : q ≤ m) :
    (q = 0 → Nonempty (ceCohomology F m 0 ≃ₗ[F] F)) ∧
      (q = 1 → Nonempty (ceCohomology F m 1 ≃ₗ[F] AltForm F (2 * m) 1)) ∧
      (∀ k : ℕ, q = k + 2 → k + 2 < 2 * p - 1 →
        Nonempty (ceCohomology F m (k + 2) ≃ₗ[F]
          AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k))) ∧
      (∀ k l : ℕ, q = k + 2 → k + 1 = l + 2 * (p - 1) →
        Nonempty (ceCohomology F m (k + 2) ≃ₗ[F]
          (AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k)) ×
            LinearMap.range (wedgeSympPow F m (p - 1) l))) :=
  ⟨fun _ ↦ lemma_H_deg0_iso F m,
   fun h1 ↦ lemma_H_deg1_iso F (by omega),
   fun k hk hkp ↦ lemma_H_charP_lt_iso p F (by omega) hkp,
   fun k l hk hkl ↦ lemma_H_charP_ge_iso p F hkl (by omega)⟩

/-! ### Cairns--Jambor Betti-Number Formula in Prime Characteristic -/

/-- Direct-sum dimension split of `H^{k+2}(h_m)` in prime characteristic `p` for
`k + 1 = l + 2 * (p - 1)` and `k + 2 ≤ m`. -/
theorem lemma_H_charP_ge_finrank_split (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p]
    {m k l : ℕ} (hkl : k + 1 = l + 2 * (p - 1)) (hkm : k + 2 ≤ m) :
    Module.finrank F (ceCohomology F m (k + 2)) =
      Module.finrank F (AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k)) +
        Module.finrank F (LinearMap.range (wedgeSympPow F m (p - 1) l)) := by
  rw [(lemma_H_charP_ge p F hkl hkm).finrank_eq, Module.finrank_prod]

private lemma wedgeSymp_domDomCongr {K : Type*} [CommRing K] (m : ℕ) {a b : ℕ}
    (h : a = b) (h' : a + 2 = b + 2) (β : AltForm K (2 * m) a) :
    (wedgeSymp K m a β).domDomCongr (finCongr h') =
      wedgeSymp K m b (β.domDomCongr (finCongr h)) := by
  subst h
  ext v
  simp

private lemma wedgeSympPow_domDomCongr {K : Type*} [CommRing K] (m t : ℕ) {a b : ℕ}
    (h : a = b) (h' : a + 2 * t = b + 2 * t) (β : AltForm K (2 * m) a) :
    (wedgeSympPow K m t a β).domDomCongr (finCongr h') =
      wedgeSympPow K m t b (β.domDomCongr (finCongr h)) := by
  subst h
  ext v
  simp

private lemma wedgeSympPow_congr_count {K : Type*} [CommRing K] (m : ℕ) {a b : ℕ}
    (h : a = b) (k : ℕ) (h' : k + 2 * a = k + 2 * b) (β : AltForm K (2 * m) k) :
    (wedgeSympPow K m a k β).domDomCongr (finCongr h') = wedgeSympPow K m b k β := by
  subst h
  ext v
  simp

private lemma wedgeSympPow_add {K : Type*} [CommRing K] (m a b k : ℕ)
    (β : AltForm K (2 * m) k) :
    (wedgeSympPow K m a (k + 2 * b) (wedgeSympPow K m b k β)).domDomCongr
        (finCongr (by omega : k + 2 * b + 2 * a = k + 2 * (b + a))) =
      wedgeSympPow K m (b + a) k β := by
  induction a with
  | zero =>
    rw [wedgeSympPow_zero]
    ext v
    simp
  | succ a ih =>
    have h1 : k + 2 * b + 2 * a = k + 2 * (b + a) := by omega
    have h2 : k + 2 * b + 2 * a + 2 = k + 2 * (b + a) + 2 := by omega
    have h3 : k + 2 * b + 2 * (a + 1) = k + 2 * (b + (a + 1)) := by omega
    have hstep :
        (wedgeSymp K m (k + 2 * b + 2 * a)
            (wedgeSympPow K m a (k + 2 * b) (wedgeSympPow K m b k β))).domDomCongr
            (finCongr h2) =
          wedgeSymp K m (k + 2 * (b + a)) (wedgeSympPow K m (b + a) k β) := by
      rw [wedgeSymp_domDomCongr m h1 h2, ih]
    have hre :
        (wedgeSympPow K m (a + 1) (k + 2 * b) (wedgeSympPow K m b k β)).domDomCongr
            (finCongr h3) =
          ((wedgeSymp K m (k + 2 * b + 2 * a)
              (wedgeSympPow K m a (k + 2 * b) (wedgeSympPow K m b k β))).domDomCongr
              (finCongr h2)).domDomCongr (finCongr (by omega)) := by
      ext v
      simp [wedgeSympPow_succ, AlternatingMap.domDomCongr_apply]
    have hba : b + a + 1 = b + (a + 1) := Nat.add_assoc b a 1
    rw [hre, hstep, ← wedgeSympPow_succ, wedgeSympPow_congr_count m hba k (by omega)]

private lemma domDomCongr_finCongr_eq_zero_iff {K : Type*} [CommRing K] {n a b : ℕ}
    (h : a = b) (f : AltForm K n a) :
    f.domDomCongr (finCongr h) = 0 ↔ f = 0 := by
  subst h
  constructor <;> intro h0 <;> ext v <;> simpa using congrArg (fun g : AltForm K n a ↦ g v) h0

private lemma ker_wedgeSympPow_eq_bot_of_lt_two (p : ℕ) {F : Type*} [Fact p.Prime]
    [Field F] [CharP F p] {m l : ℕ} (hl : l < 2) (hlm : l + 2 * (p - 1) < m) :
    LinearMap.ker (wedgeSympPow F m (p - 1) l) = ⊥ := by
  have haux : ∀ t ≤ p - 1, ∀ x : AltForm F (2 * m) l,
      wedgeSympPow F m t l x = 0 → x = 0 := by
    intro t ht x hx
    induction t with
    | zero =>
      rw [wedgeSympPow_zero] at hx
      exact hx
    | succ t ih =>
      rw [wedgeSympPow_succ] at hx
      have hker : wedgeSympPow F m t l x ∈ LinearMap.ker (wedgeSymp F m (l + 2 * t)) := hx
      rw [ker_wedgeSymp_eq_bot_of_charP_of_lt (F := F) m p (by omega) (by omega),
        Submodule.mem_bot] at hker
      exact ih (by omega) hker
  rw [LinearMap.ker_eq_bot']
  exact fun x hx ↦ haux (p - 1) le_rfl x hx

private lemma ker_wedgeSympPow_eq_range_wedgeSymp (p : ℕ) {F : Type*} [Fact p.Prime]
    [Field F] [CharP F p] {m k : ℕ} (hk : k + 2 + 2 * (p - 1) < m) :
    LinearMap.ker (wedgeSympPow F m (p - 1) (k + 2)) = LinearMap.range (wedgeSymp F m k) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  ext x
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have haux : ∀ s ≤ p - 1, ∀ y : AltForm F (2 * m) (k + 2),
        wedgeSympPow F m s (k + 2) y = 0 →
          ∃ z : AltForm F (2 * m) k, wedgeSymp F m k z = y := by
      intro s hs y hy
      induction s generalizing y with
      | zero =>
        rw [wedgeSympPow_zero] at hy
        exact ⟨0, by rw [map_zero, hy]⟩
      | succ s ih =>
        rw [wedgeSympPow_succ] at hy
        by_cases hlt : (k + 2) + 2 * s < 2 * (p - 1)
        · have hker : wedgeSympPow F m s (k + 2) y ∈
              LinearMap.ker (wedgeSymp F m ((k + 2) + 2 * s)) := hy
          rw [ker_wedgeSymp_eq_bot_of_charP_of_lt (F := F) m p (by omega) hlt,
            Submodule.mem_bot] at hker
          exact ih (by omega) y hker
        · set r := (k + 2) + 2 * s - 2 * (p - 1)
          have hr_eq : (k + 2) + 2 * s = r + 2 * (p - 1) := by omega
          have hr_eq2 : (k + 2) + 2 * s + 2 = r + 2 * (p - 1) + 2 := by omega
          have hker_rw : wedgeSymp F m (r + 2 * (p - 1))
              ((wedgeSympPow F m s (k + 2) y).domDomCongr (finCongr hr_eq)) = 0 := by
            rw [← wedgeSymp_domDomCongr m hr_eq hr_eq2 (wedgeSympPow F m s (k + 2) y), hy]
            ext v
            simp
          have hmem : (wedgeSympPow F m s (k + 2) y).domDomCongr (finCongr hr_eq) ∈
              LinearMap.range (wedgeSympPow F m (p - 1) r) := by
            rw [← ker_wedgeSymp_eq_range_wedgeSympPow_of_charP (F := F) m p (by omega)]
            exact hker_rw
          rcases hmem with ⟨z, hz⟩
          set t := p - 2 - s
          have hrt : r + 2 * t = k := by omega
          have hrt2 : r + 2 * (t + 1) = k + 2 := by omega
          set w : AltForm F (2 * m) k := (wedgeSympPow F m t r z).domDomCongr (finCongr hrt)
          have hw_wedge : wedgeSymp F m k w =
              (wedgeSympPow F m (t + 1) r z).domDomCongr (finCongr hrt2) := by
            dsimp [w]
            rw [← wedgeSymp_domDomCongr m hrt (by omega : r + 2 * t + 2 = k + 2),
              wedgeSympPow_succ]
          have hpow_w : wedgeSympPow F m s (k + 2) (wedgeSymp F m k w) =
              wedgeSympPow F m s (k + 2) y := by
            have ha1 : r + 2 * (t + 1) + 2 * s = r + 2 * ((t + 1) + s) := by omega
            have ha2 : r + 2 * ((t + 1) + s) = r + 2 * (p - 1) := by omega
            have ha3 : r + 2 * (t + 1) + 2 * s = r + 2 * (p - 1) := by omega
            have h1 : (wedgeSympPow F m s (k + 2) (wedgeSymp F m k w)).domDomCongr
                (finCongr hr_eq) =
                (wedgeSympPow F m s (r + 2 * (t + 1)) (wedgeSympPow F m (t + 1) r z)).domDomCongr
                  (finCongr ha3) := by
              rw [hw_wedge, ← wedgeSympPow_domDomCongr m s hrt2 (by omega),
                AlternatingMap.domDomCongr_finCongr_trans]
            have h2 : (wedgeSympPow F m s (r + 2 * (t + 1))
                (wedgeSympPow F m (t + 1) r z)).domDomCongr (finCongr ha3) =
                wedgeSympPow F m (p - 1) r z := by
              rw [← AlternatingMap.domDomCongr_finCongr_trans ha1 ha2,
                wedgeSympPow_add, wedgeSympPow_congr_count m (by omega) r (by omega)]
            have h3 : (wedgeSympPow F m s (k + 2) (wedgeSymp F m k w)).domDomCongr
                (finCongr hr_eq) = (wedgeSympPow F m s (k + 2) y).domDomCongr (finCongr hr_eq) :=
              h1.trans (h2.trans hz)
            have h4 : (wedgeSympPow F m s (k + 2) (wedgeSymp F m k w - y)).domDomCongr
                (finCongr hr_eq) = 0 := by
              ext v
              have hv := congrArg (fun g : AltForm F (2 * m) (r + 2 * (p - 1)) ↦ g v) h3
              simpa [AlternatingMap.domDomCongr_apply, map_sub] using sub_eq_zero.mpr hv
            rw [domDomCongr_finCongr_eq_zero_iff hr_eq, map_sub] at h4
            exact sub_eq_zero.mp h4
          obtain ⟨u, hu⟩ := ih (by omega) (y - wedgeSymp F m k w)
            (by rw [map_sub, hpow_w, sub_self])
          exact ⟨w + u, by rw [map_add, hu]; abel⟩
    exact haux (p - 1) le_rfl x hx
  · rintro ⟨z, rfl⟩
    have h1 : wedgeSymp F m k z = wedgeSympPow F m 1 k z := by
      rw [wedgeSympPow_succ, wedgeSympPow_zero]
      rfl
    have ha1 : k + 2 * 1 + 2 * (p - 1) = k + 2 * (1 + (p - 1)) := by omega
    have ha2 : k + 2 * (1 + (p - 1)) = k + 2 * p := by omega
    have ha3 : (k + 2) + 2 * (p - 1) = k + 2 * p := by omega
    have h0 : (wedgeSympPow F m (p - 1) (k + 2) (wedgeSymp F m k z)).domDomCongr
        (finCongr ha3) = 0 := by
      rw [h1, ← AlternatingMap.domDomCongr_finCongr_trans ha1 ha2,
        wedgeSympPow_add, wedgeSympPow_congr_count m (by omega) k (by omega),
        wedgeSympPow_prime_eq_zero, LinearMap.zero_apply]
    exact (domDomCongr_finCongr_eq_zero_iff ha3 _).mp h0

private noncomputable def ceQuotFinrank (F : Type*) [Field F] (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2 * m
  | k + 2 => Module.finrank F (AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k))

private lemma finrank_altForm (F : Type*) [Field F] (m d : ℕ) :
    Module.finrank F (AltForm F (2 * m) d) = (2 * m).choose d := by
  rw [AlternatingMap.finrank_eq_choose (R := F) (M := Fin (2 * m) → F), Module.finrank_pi,
    Fintype.card_fin]

private lemma finrank_range_wedgeSympPow_eq (p : ℕ) (F : Type*) [Fact p.Prime] [Field F]
    [CharP F p] {m l : ℕ} (hlm : l + 2 * (p - 1) < m) :
    Module.finrank F (LinearMap.range (wedgeSympPow F m (p - 1) l)) =
      ceQuotFinrank F m l := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (wedgeSympPow F m (p - 1) l)
  rw [finrank_altForm] at hrk
  match l with
  | 0 =>
    have hker : Module.finrank F (LinearMap.ker (wedgeSympPow F m (p - 1) 0)) = 0 := by
      rw [ker_wedgeSympPow_eq_bot_of_lt_two p (by decide) hlm, finrank_bot]
    rw [hker, Nat.choose_zero_right] at hrk
    simpa [ceQuotFinrank] using hrk
  | 1 =>
    have hker : Module.finrank F (LinearMap.ker (wedgeSympPow F m (p - 1) 1)) = 0 := by
      rw [ker_wedgeSympPow_eq_bot_of_lt_two p (by decide) hlm, finrank_bot]
    rw [hker, Nat.choose_one_right] at hrk
    simpa [ceQuotFinrank] using hrk
  | r + 2 =>
    have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range (wedgeSymp F m r))
    rw [finrank_altForm] at hquot
    have hker : LinearMap.ker (wedgeSympPow F m (p - 1) (r + 2)) =
        LinearMap.range (wedgeSymp F m r) :=
      ker_wedgeSympPow_eq_range_wedgeSymp p hlm
    rw [hker] at hrk
    change ceQuotFinrank F m (r + 2) + Module.finrank F (LinearMap.range (wedgeSymp F m r)) =
      (2 * m).choose (r + 2) at hquot
    omega

private lemma ceQuotFinrank_int_rec (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p]
    (m k : ℕ) (hkm : k + 2 ≤ m) :
    (ceQuotFinrank F m (k + 2) : ℤ) =
      ((2 * m).choose (k + 2) : ℤ) - ((2 * m).choose k : ℤ) +
        if 2 * p ≤ k + 2 then (ceQuotFinrank F m (k + 2 - 2 * p) : ℤ) else 0 := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (wedgeSymp F m k))
  have h2 := LinearMap.finrank_range_add_finrank_ker (wedgeSymp F m k)
  rw [finrank_altForm] at h1 h2
  change ceQuotFinrank F m (k + 2) + Module.finrank F (LinearMap.range (wedgeSymp F m k)) =
    (2 * m).choose (k + 2) at h1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hlt : k < 2 * (p - 1)
  · have hker : Module.finrank F (LinearMap.ker (wedgeSymp F m k)) = 0 := by
      rw [ker_wedgeSymp_eq_bot_of_charP_of_lt (F := F) m p (by omega) hlt, finrank_bot]
    have hnot : ¬ (2 * p ≤ k + 2) := by omega
    simp only [hnot, ↓reduceIte]
    omega
  · have hle : 2 * p ≤ k + 2 := by omega
    simp only [hle, ↓reduceIte]
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 * (p - 1) := ⟨k - 2 * (p - 1), by omega⟩
    have hl_eq : l + 2 * (p - 1) + 2 - 2 * p = l := by omega
    rw [hl_eq]
    have hker : Module.finrank F (LinearMap.ker (wedgeSymp F m (l + 2 * (p - 1)))) =
        ceQuotFinrank F m l := by
      rw [ker_wedgeSymp_eq_range_wedgeSympPow_of_charP (F := F) m p (by omega),
        finrank_range_wedgeSympPow_eq p F (by omega)]
    omega

private def bettiS (m p q : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (q / (2 * p)), ((2 * m).choose (q - 2 * i * p) : ℤ)

private lemma bettiS_eq_zero_of_lt (m p q : ℕ) (hq : q < 2 * p) : bettiS m p q = 0 := by
  simp [bettiS, Nat.div_eq_of_lt hq]

private lemma icc_one_succ (M : ℕ) :
    Finset.Icc 1 (M + 1) = insert 1 (Finset.image (· + 1) (Finset.Icc 1 M)) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro ⟨hi1, hi2⟩
    by_cases h1 : i = 1
    · exact Or.inl h1
    · exact Or.inr ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
  · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega

private lemma bettiS_shift (m p q : ℕ) (hp : 0 < p) (hq : 2 * p ≤ q) :
    bettiS m p q = ((2 * m).choose (q - 2 * p) : ℤ) + bettiS m p (q - 2 * p) := by
  have hdiv : q / (2 * p) = (q - 2 * p) / (2 * p) + 1 :=
    Nat.div_eq_sub_div (by omega) hq
  dsimp [bettiS]
  rw [hdiv, icc_one_succ, Finset.sum_insert (by simp),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hfirst : q - 2 * 1 * p = q - 2 * p := by ring_nf
  rw [hfirst]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : q - 2 * (j + 1) * p = q - 2 * p - 2 * j * p := by
    have hmul : 2 * (j + 1) * p = 2 * p + 2 * j * p := by ring
    omega
  rw [hsub]

private lemma ceQuotFinrank_eq_bettiS (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p]
    (m d : ℕ) (hdm : d ≤ m) :
    (ceQuotFinrank F m d : ℤ) =
      ((2 * m).choose d : ℤ) - (if 2 ≤ d then ((2 * m).choose (d - 2) : ℤ) else 0) +
        bettiS m p d - (if 2 ≤ d then bettiS m p (d - 2) else 0) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      simp [ceQuotFinrank, bettiS_eq_zero_of_lt m p 0 (by omega)]
    | 1 =>
      simp [ceQuotFinrank, bettiS_eq_zero_of_lt m p 1 (by omega)]
    | k + 2 =>
      rw [ceQuotFinrank_int_rec p F m k hdm]
      have hk2 : 2 ≤ k + 2 := by omega
      have hk_sub : k + 2 - 2 = k := by omega
      simp only [hk2, ↓reduceIte, hk_sub]
      by_cases hlt : k + 2 < 2 * p
      · have hnot : ¬ (2 * p ≤ k + 2) := by omega
        simp only [hnot, ↓reduceIte]
        rw [bettiS_eq_zero_of_lt m p (k + 2) hlt, bettiS_eq_zero_of_lt m p k (by omega)]
        ring
      · have hle : 2 * p ≤ k + 2 := by omega
        simp only [hle, ↓reduceIte]
        set a := k + 2 - 2 * p
        have hih := ih a (by omega) (by omega)
        rw [hih, bettiS_shift m p (k + 2) hp hle]
        have htail : (if 2 ≤ a then ((2 * m).choose (a - 2) : ℤ) else 0) +
            (if 2 ≤ a then bettiS m p (a - 2) else 0) = bettiS m p k := by
          by_cases ha : 2 ≤ a
          · simp only [ha, ↓reduceIte]
            have ha2 : a - 2 = k - 2 * p := by omega
            rw [ha2, bettiS_shift m p k hp (by omega)]
          · simp only [ha, ↓reduceIte, zero_add]
            rw [bettiS_eq_zero_of_lt m p k (by omega)]
        linarith only [hih, htail]

private lemma bettiS_add_bettiS_succ (m p n : ℕ) (hp : 0 < p) :
    bettiS m p n + bettiS m p (n + 1) =
      ∑ i ∈ Finset.Icc 1 ((n + 1) / (2 * p)),
        ((2 * m + 1).choose (n + 1 - 2 * i * p) : ℤ) := by
  dsimp [bettiS]
  set K := n / (2 * p)
  have hK : K * (2 * p) ≤ n := Nat.div_mul_le_self n (2 * p)
  have hdiv_mod : K * (2 * p) + n % (2 * p) = n := by
    simpa [K, Nat.mul_comm] using Nat.div_add_mod n (2 * p)
  have hmod_lt : n % (2 * p) < 2 * p := Nat.mod_lt n (by omega)
  have hmul_gt : n < (K + 1) * (2 * p) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv_le : K ≤ (n + 1) / (2 * p) := Nat.div_le_div_right (Nat.le_succ n)
  have hdiv_lt : (n + 1) / (2 * p) ≤ K + 1 := by
    have hlt2 : n + 1 < (K + 2) * (2 * p) := by
      rw [Nat.add_mul]
      have h2p : 2 * (2 * p) = 2 * p + 2 * p := by ring
      omega
    have hdiv2 : (n + 1) / (2 * p) < K + 2 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2)
    omega
  have hpasc : ∀ i ∈ Finset.Icc 1 K,
      ((2 * m).choose (n - 2 * i * p) : ℤ) + ((2 * m).choose (n + 1 - 2 * i * p) : ℤ) =
        ((2 * m + 1).choose (n + 1 - 2 * i * p) : ℤ) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hle : 2 * i * p ≤ n := by
      have h1 : i * (2 * p) ≤ K * (2 * p) := Nat.mul_le_mul_right (2 * p) hi.2
      have hcomm : 2 * i * p = i * (2 * p) := by ring
      omega
    have hsucc : n + 1 - 2 * i * p = (n - 2 * i * p) + 1 := by omega
    rw [hsucc, Nat.choose_succ_succ]
    push_cast
    ring
  rcases Nat.eq_or_lt_of_le hdiv_le with hEq | hLt
  · rw [← hEq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpasc
  · have hEq : (n + 1) / (2 * p) = K + 1 := by omega
    rw [hEq, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K))]
    have hmul_le : (K + 1) * (2 * p) ≤ n + 1 := by
      rw [← hEq]
      exact Nat.div_mul_le_self (n + 1) (2 * p)
    have hlast : n + 1 - 2 * (K + 1) * p = 0 := by
      have : 2 * (K + 1) * p = (K + 1) * (2 * p) := by ring
      omega
    rw [hlast, Nat.choose_zero_right, Nat.choose_zero_right]
    have hsum : (∑ i ∈ Finset.Icc 1 K, ((2 * m).choose (n - 2 * i * p) : ℤ)) +
        ∑ i ∈ Finset.Icc 1 K, ((2 * m).choose (n + 1 - 2 * i * p) : ℤ) =
        ∑ i ∈ Finset.Icc 1 K, ((2 * m + 1).choose (n + 1 - 2 * i * p) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpasc
    linarith only [hsum]

/-- Cairns--Jambor Betti-number formula for `H^q(h_m)` in prime characteristic `p` for all
`2 ≤ q ≤ m`. -/
theorem lemma_H_charP_betti (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p]
    {m q : ℕ} (hq2 : 2 ≤ q) (hqm : q ≤ m) :
    (Module.finrank F (ceCohomology F m q) : ℤ) =
      ((2 * m).choose q : ℤ) - ((2 * m).choose (q - 2) : ℤ) +
        (∑ i ∈ Finset.Icc 1 ((q + 1) / (2 * p)),
          ((2 * m + 1).choose (q + 1 - 2 * i * p) : ℤ)) -
        (∑ i ∈ Finset.Icc 1 ((q - 1) / (2 * p)),
          ((2 * m + 1).choose (q - 1 - 2 * i * p) : ℤ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq2
  have hk_sub : k + 2 - 2 = k := by omega
  by_cases hlt : k + 2 < 2 * p - 1
  · have hdiv1 : (k + 2 + 1) / (2 * p) = 0 := Nat.div_eq_of_lt (by omega)
    have hdiv2 : (k + 2 - 1) / (2 * p) = 0 := Nat.div_eq_of_lt (by omega)
    simp only [hdiv1, hdiv2, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty,
      add_zero, sub_zero, hk_sub]
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (wedgeSymp F m k))
    have h2 := LinearMap.finrank_range_add_finrank_ker (wedgeSymp F m k)
    have hker : Module.finrank F (LinearMap.ker (wedgeSymp F m k)) = 0 := by
      rw [ker_wedgeSymp_eq_bot_of_charP_of_lt (F := F) m p (by omega) (by omega), finrank_bot]
    rw [finrank_altForm] at h1 h2
    rw [(lemma_H_charP_lt p F hqm hlt).finrank_eq]
    omega
  · set l := k + 1 - 2 * (p - 1)
    have hkl : k + 1 = l + 2 * (p - 1) := by omega
    rw [lemma_H_charP_ge_finrank_split p F hkl hqm,
      finrank_range_wedgeSympPow_eq p F (by omega)]
    change (ceQuotFinrank F m (k + 2) + ceQuotFinrank F m l : ℤ) = _
    push_cast
    rw [ceQuotFinrank_eq_bettiS p F m (k + 2) hqm, ceQuotFinrank_eq_bettiS p F m l (by omega)]
    have hk2 : 2 ≤ k + 2 := by omega
    simp only [hk2, ↓reduceIte, hk_sub]
    have hl_head : ((2 * m).choose l : ℤ) + bettiS m p l = bettiS m p (k + 3) := by
      have hl_eq : k + 3 - 2 * p = l := by omega
      rw [← hl_eq, ← bettiS_shift m p (k + 3) hp (by omega)]
    have hl_tail : (if 2 ≤ l then ((2 * m).choose (l - 2) : ℤ) else 0) +
        (if 2 ≤ l then bettiS m p (l - 2) else 0) = bettiS m p (k + 1) := by
      by_cases hl2 : 2 ≤ l
      · simp only [hl2, ↓reduceIte]
        have hl2_eq : k + 1 - 2 * p = l - 2 := by omega
        rw [← hl2_eq, ← bettiS_shift m p (k + 1) hp (by omega)]
      · simp only [hl2, ↓reduceIte, zero_add]
        rw [bettiS_eq_zero_of_lt m p (k + 1) (by omega)]
    have hsum1 := bettiS_add_bettiS_succ m p (k + 2) hp
    have hsum2 := bettiS_add_bettiS_succ m p k hp
    rw [← hsum1, ← hsum2]
    linarith only [hl_head, hl_tail]

/-- Cairns--Jambor Betti-number formula for `H^q(h_m)` in prime characteristic `p` at and above the
modular threshold `2 * p - 1 ≤ q ≤ m`. -/
theorem lemma_H_charP_ge_finrank (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p]
    {m q : ℕ} (hqp : 2 * p - 1 ≤ q) (hqm : q ≤ m) :
    (Module.finrank F (ceCohomology F m q) : ℤ) =
      ((2 * m).choose q : ℤ) - ((2 * m).choose (q - 2) : ℤ) +
        (∑ i ∈ Finset.Icc 1 ((q + 1) / (2 * p)),
          ((2 * m + 1).choose (q + 1 - 2 * i * p) : ℤ)) -
        (∑ i ∈ Finset.Icc 1 ((q - 1) / (2 * p)),
          ((2 * m + 1).choose (q - 1 - 2 * i * p) : ℤ)) :=
  lemma_H_charP_betti p F (by have := (Fact.out : p.Prime).two_le; omega) hqm

end OrdinaryCohomology

end Papers.arxiv_2402_14249

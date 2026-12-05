module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, "On self-homeomorphisms of
   the Mac\'ias space", arXiv:2411.06661, https://arxiv.org/abs/2411.06661. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Connected.Ultraconnected
public import PaperLib.Topology.Instances.ArithmeticTopology

/-!
# Preliminaries and First Properties of Self-Homeomorphisms of the Macías Space

This module formalizes Section 2 and the first half of Section 3 of Jhixon Macías,
"On self-homeomorphisms of the Macías space" (`arXiv:2411.06661`), under standard Lean axioms:

1. **Topological and closure preliminaries on `MaciasSpace`**: multiple sets `mulSet`,
   power-invariance of basic coprime sets `MaciasSpace.sigma`, hyperconnectedness and
   ultraconnectedness, multiplicativity and power-invariance of basic coprime sets, infinitude and
   arithmetic-progression decomposition of basic coprime sets, complementation of prime coprime
   sets, density of `{1}`, prime-factor characterization of singleton closures, and
   multiplicativity and power-invariance of singleton closures (`thpreli_part1` through
   `thpreli_part7`, combined in `thpreli`).
2. **Non-rigidity of `MaciasSpace`**: construction of the involution `swapTwoFourFun` swapping `2`
   and `4`, verification that it defines a self-homeomorphism `swapTwoFour : MaciasSpace ≃ₜ
   MaciasSpace` distinct from the identity, and proof that `MaciasSpace` is not topologically rigid
   (`not_isTopologicallyRigid_maciasSpace`).
3. **First structural lemmas for self-homeomorphisms**: every self-homeomorphism fixes `1`
   (`homeomorph_apply_one`), preserves singleton closures of products
   (`closure_singleton_homeomorph_mul`), maps each prime `p` to a positive power of a prime image
   `h ⟨p ^ γ⟩` (`homeomorph_prime_eq_pow_prime`), and induces a bijection between the prime-power
   sets `primePowerSet p` and `primePowerSet (h ⟨p ^ γ⟩).val` (`homeomorph_prime_unique`,
   `homeomorph_prime_pow_exists`, `homeomorph_prime_inj`, `homeomorph_image_primePowerSet`).

## Main declarations

- `Papers.arxiv_2411_06661.mulSet`, `Papers.arxiv_2411_06661.mulSet_def`,
  `Papers.arxiv_2411_06661.mem_mulSet_iff`, `Papers.arxiv_2411_06661.sigma_pow`,
  `Papers.arxiv_2411_06661.compl_sigma_prime`, `Papers.arxiv_2411_06661.dense_singleton_one`,
  `Papers.arxiv_2411_06661.closure_singleton_one`,
  `Papers.arxiv_2411_06661.closure_singleton_eq_biInter_primeFactors`,
  `Papers.arxiv_2411_06661.closure_singleton_eq_mulSet_prod_primeFactors`,
  `Papers.arxiv_2411_06661.closure_singleton_pow`,
  `Papers.arxiv_2411_06661.closure_singleton_prime`,
  `Papers.arxiv_2411_06661.closure_singleton_prime_pow`,
  `Papers.arxiv_2411_06661.mulSet_eq_iff`,
  `Papers.arxiv_2411_06661.ultraconnectedSpace_maciasSpace`.
- `Papers.arxiv_2411_06661.thpreli_part1`, `Papers.arxiv_2411_06661.thpreli_part2`,
  `Papers.arxiv_2411_06661.thpreli_part3`, `Papers.arxiv_2411_06661.thpreli_part4`,
  `Papers.arxiv_2411_06661.thpreli_part5`, `Papers.arxiv_2411_06661.thpreli_part6`,
  `Papers.arxiv_2411_06661.thpreli_part7`, `Papers.arxiv_2411_06661.thpreli`.
- `Papers.arxiv_2411_06661.swapTwoFourFun`, `Papers.arxiv_2411_06661.swapTwoFourEquiv`,
  `Papers.arxiv_2411_06661.swapTwoFour`, `Papers.arxiv_2411_06661.swapTwoFour_ne_refl`,
  `Papers.arxiv_2411_06661.not_isTopologicallyRigid_maciasSpace`.
- `Papers.arxiv_2411_06661.homeomorph_apply_one`,
  `Papers.arxiv_2411_06661.closure_singleton_homeomorph_mul`,
  `Papers.arxiv_2411_06661.homeomorph_prime_eq_pow_prime`.
- `Papers.arxiv_2411_06661.primePowerSet`,
  `Papers.arxiv_2411_06661.homeomorph_prime_unique`,
  `Papers.arxiv_2411_06661.homeomorph_prime_pow_exists`,
  `Papers.arxiv_2411_06661.homeomorph_prime_inj`,
  `Papers.arxiv_2411_06661.homeomorph_image_primePowerSet`.

## Source correspondence

- `arXiv:2411.06661`, Section 2, Theorem `\label{thpreli}`:
  `thpreli_part1`, `thpreli_part2`, `thpreli_part3`, `thpreli_part4`, `thpreli_part5`,
  `thpreli_part6`, `thpreli_part7`, `thpreli`.
- `arXiv:2411.06661`, Section 3, Example `\label{exam1}` and following proposition:
  `swapTwoFourFun`, `swapTwoFourEquiv`, `swapTwoFour`, `swapTwoFour_ne_refl`,
  `not_isTopologicallyRigid_maciasSpace`.
- `arXiv:2411.06661`, Section 3, Lemma `\label{lem1h}`: `homeomorph_apply_one`.
- `arXiv:2411.06661`, Section 3, Lemma `\label{lem2h}`: `closure_singleton_homeomorph_mul`.
- `arXiv:2411.06661`, Section 3, Lemma `\label{lem3h}`: `homeomorph_prime_eq_pow_prime`.
- `arXiv:2411.06661`, Section 3, Remark `\label{rem1h}`:
  `primePowerSet`, `homeomorph_prime_unique`, `homeomorph_prime_pow_exists`,
  `homeomorph_prime_inj`, `homeomorph_image_primePowerSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06661

open Set Topology

/-! ### Section 2: Topological and Closure Preliminaries on `MaciasSpace` -/

/-- The multiple set `n · ℕ+` consisting of all points `x : MaciasSpace` divisible by `n : ℕ+`. -/
def mulSet (n : ℕ+) : Set MaciasSpace := {x | (n : ℕ) ∣ x.natVal}

/-- Definitional unfolding of `mulSet`. -/
theorem mulSet_def (n : ℕ+) : mulSet n = {x | (n : ℕ) ∣ x.natVal} := rfl

/-- Membership characterization for `mulSet`. -/
@[simp, grind =]
theorem mem_mulSet_iff {n : ℕ+} {x : MaciasSpace} :
    x ∈ mulSet n ↔ (n : ℕ) ∣ x.natVal := Iff.rfl

/-- Raising the index of `MaciasSpace.sigma` to any positive power leaves the set unchanged. -/
theorem sigma_pow (n α : ℕ+) : MaciasSpace.sigma (n ^ (α : ℕ)) = MaciasSpace.sigma n := by
  ext x
  simp [PNat.pow_coe, Nat.coprime_pow_left_iff α.pos]

/-- For every prime `p`, the complement of `MaciasSpace.sigma p` is `mulSet p`. -/
theorem compl_sigma_prime {p : ℕ+} (hp : (p : ℕ).Prime) :
    (MaciasSpace.sigma p)ᶜ = mulSet p := by
  ext x
  simp only [mem_compl_iff, MaciasSpace.mem_sigma_iff, mem_mulSet_iff, hp.coprime_iff_not_dvd,
    not_not]

/-- The point `MaciasSpace.ofNat 1` belongs to every nonempty open subset of `MaciasSpace`. -/
theorem one_mem_of_isOpen_nonempty {U : Set MaciasSpace} (hU : IsOpen U) (hne : U.Nonempty) :
    MaciasSpace.ofNat 1 ∈ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, _, hsub⟩ := MaciasSpace.exists_sigma_subset hU hx
  exact hsub (MaciasSpace.one_mem_sigma n)

/-- The singleton `{MaciasSpace.ofNat 1}` is dense in `MaciasSpace`. -/
theorem dense_singleton_one : Dense ({MaciasSpace.ofNat 1} : Set MaciasSpace) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  exact ⟨MaciasSpace.ofNat 1, one_mem_of_isOpen_nonempty hU hne, rfl⟩

/-- The closure of `{MaciasSpace.ofNat 1}` in `MaciasSpace` is all of `MaciasSpace`. -/
theorem closure_singleton_one : closure ({MaciasSpace.ofNat 1} : Set MaciasSpace) = Set.univ :=
  dense_singleton_one.closure_eq

/-- `MaciasSpace` is ultraconnected: the closures of any two singletons `{x}` and `{y}` meet at
`x * y`. -/
theorem ultraconnectedSpace_maciasSpace : UltraconnectedSpace MaciasSpace where
  isPreultraconnected_univ :=
    (preultraconnectedSpace_iff_closure_singleton_inter_forall.mpr fun x y ↦ by
      refine ⟨x * y, ?_, ?_⟩
      · rw [MaciasSpace.mem_closure_singleton_iff]
        intro p _ hpx
        exact dvd_mul_of_dvd_left hpx _
      · rw [MaciasSpace.mem_closure_singleton_iff]
        intro p _ hpy
        exact dvd_mul_of_dvd_right hpy _).isPreultraconnected_univ
  toNonempty := ⟨MaciasSpace.ofNat 1⟩

private lemma mem_biInter_mulSet {s : Finset ℕ}
    {hpos : ∀ p ∈ s, 0 < p} {x : MaciasSpace} :
    x ∈ (⋂ (p : ℕ) (hp : p ∈ s), mulSet ⟨p, hpos p hp⟩) ↔ ∀ p ∈ s, p ∣ x.natVal := by
  constructor
  · intro hx p hp
    exact (mem_iInter.mp ((mem_iInter.mp hx) p)) hp
  · intro hx
    refine mem_iInter.mpr fun p ↦ mem_iInter.mpr fun hp ↦ ?_
    exact hx p hp

private lemma prime_not_dvd_finset_prod {a : ℕ} (ha : a.Prime) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hnot : a ∉ s) : ¬ a ∣ ∏ p ∈ s, p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ha.ne_one]
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb]
    intro hdvd
    rcases ha.dvd_mul.mp hdvd with hab | has
    · have hb_prime := hs b (Finset.mem_insert_self b s)
      have heq : a = b := ((Nat.dvd_prime hb_prime).mp hab).resolve_left ha.ne_one
      exact hnot (heq ▸ Finset.mem_insert_self a s)
    · exact ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
        (fun hmem ↦ hnot (Finset.mem_insert_of_mem hmem)) has

private lemma finset_prod_primes_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {m : ℕ} (hm : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      ha_prime.coprime_iff_not_dvd.mpr
        (prime_not_dvd_finset_prod ha_prime (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)) ha)
    exact hcop.mul_dvd_of_dvd_of_dvd (hm a (Finset.mem_insert_self a s))
      (ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hm p (Finset.mem_insert_of_mem hp)))

/-- For `1 < n`, the closure of `{⟨n⟩}` in `MaciasSpace` is the intersection of the prime-multiple
sets `mulSet p` over `p ∈ (n : ℕ).primeFactors`. -/
theorem closure_singleton_eq_biInter_primeFactors {n : ℕ+} (hn : 1 < n) :
    closure ({⟨n⟩} : Set MaciasSpace) =
      ⋂ (p : ℕ) (hp : p ∈ (n : ℕ).primeFactors),
        mulSet ⟨p, (Nat.prime_of_mem_primeFactors hp).pos⟩ := by
  have hn_ne : (n : ℕ) ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)
  ext ⟨x⟩
  rw [MaciasSpace.mem_closure_singleton_iff, mem_biInter_mulSet]
  simp only [MaciasSpace.natVal_mk]
  exact ⟨fun h p hp ↦ h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
    fun h p hp hpn ↦ h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn_ne⟩)⟩

/-- For `1 < n`, the closure of `{⟨n⟩}` in `MaciasSpace` equals `mulSet` of the radical of `n`
(the product of its distinct prime factors). -/
theorem closure_singleton_eq_mulSet_prod_primeFactors {n : ℕ+} (hn : 1 < n) :
    closure ({⟨n⟩} : Set MaciasSpace) =
      mulSet ⟨∏ p ∈ (n : ℕ).primeFactors, p,
        Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos⟩ := by
  rw [closure_singleton_eq_biInter_primeFactors hn]
  ext x
  rw [mem_biInter_mulSet]
  change (∀ p ∈ (n : ℕ).primeFactors, p ∣ x.natVal) ↔
    (∏ p ∈ (n : ℕ).primeFactors, p) ∣ x.natVal
  exact ⟨finset_prod_primes_dvd fun _ hp ↦ Nat.prime_of_mem_primeFactors hp,
    fun h p hp ↦ (Finset.dvd_prod_of_mem (fun q ↦ q) hp).trans h⟩

/-- Raising `n` to any positive power does not change the closure of `{⟨n⟩}` in `MaciasSpace`. -/
theorem closure_singleton_pow (n α : ℕ+) :
    closure ({⟨n ^ (α : ℕ)⟩} : Set MaciasSpace) = closure ({⟨n⟩} : Set MaciasSpace) := by
  ext ⟨x⟩
  simp only [MaciasSpace.mem_closure_singleton_iff, MaciasSpace.natVal_mk, PNat.pow_coe]
  exact ⟨fun h p hp hpn ↦ h p hp (dvd_pow hpn α.ne_zero),
    fun h p hp hpn ↦ h p hp (hp.dvd_of_dvd_pow hpn)⟩

/-- For a prime `p`, the closure of `{⟨p⟩}` in `MaciasSpace` is `mulSet p`. -/
theorem closure_singleton_prime {p : ℕ+} (hp : (p : ℕ).Prime) :
    closure ({⟨p⟩} : Set MaciasSpace) = mulSet p := by
  ext ⟨x⟩
  simp only [MaciasSpace.mem_closure_singleton_iff, mem_mulSet_iff, MaciasSpace.natVal_mk]
  exact ⟨fun h ↦ h p hp dvd_rfl, fun h q hq hqp ↦ hqp.trans h⟩

/-- For a prime `p` and any positive exponent `α`, the closure of `{⟨p ^ (α : ℕ)⟩}` in
`MaciasSpace` is `mulSet p`. -/
theorem closure_singleton_prime_pow {p : ℕ+} (hp : (p : ℕ).Prime) (α : ℕ+) :
    closure ({⟨p ^ (α : ℕ)⟩} : Set MaciasSpace) = mulSet p := by
  rw [closure_singleton_pow, closure_singleton_prime hp]

/-- Equality of multiple sets `mulSet a = mulSet b` is equivalent to `a = b`. -/
theorem mulSet_eq_iff {a b : ℕ+} : mulSet a = mulSet b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hab : (b : ℕ) ∣ (a : ℕ) := by
    have ha : (⟨a⟩ : MaciasSpace) ∈ mulSet a := by simp
    rw [h, mem_mulSet_iff, MaciasSpace.natVal_mk] at ha
    exact ha
  have hba : (a : ℕ) ∣ (b : ℕ) := by
    have hb : (⟨b⟩ : MaciasSpace) ∈ mulSet b := by simp
    rw [← h, mem_mulSet_iff, MaciasSpace.natVal_mk] at hb
    exact hb
  exact PNat.eq (Nat.dvd_antisymm hba hab)

/-- The Macías space is both hyperconnected (`IrreducibleSpace`) and ultraconnected. -/
theorem thpreli_part1 :
    IrreducibleSpace MaciasSpace ∧ UltraconnectedSpace MaciasSpace :=
  ⟨{ isPreirreducible_univ := fun U V hU hV hUne hVne ↦ by
       rw [univ_inter] at hUne hVne ⊢
       exact ⟨MaciasSpace.ofNat 1, one_mem_of_isOpen_nonempty hU hUne,
         one_mem_of_isOpen_nonempty hV hVne⟩
     toNonempty := ⟨MaciasSpace.ofNat 1⟩ },
   ultraconnectedSpace_maciasSpace⟩

/-- Basic coprime sets in `MaciasSpace` convert multiplication into binary intersection and are
invariant under raising the index to any positive power. -/
theorem thpreli_part2 (n m α : ℕ+) :
    MaciasSpace.sigma (n * m) = MaciasSpace.sigma n ∩ MaciasSpace.sigma m ∧
      MaciasSpace.sigma (n ^ (α : ℕ)) = MaciasSpace.sigma n :=
  ⟨MaciasSpace.sigma_mul n m, sigma_pow n α⟩

/-- Every basic coprime set `MaciasSpace.sigma n` is infinite and decomposes as the union of all
coprime arithmetic progressions modulo `n` with initial term `1 ≤ m ≤ n`. -/
theorem thpreli_part3 (n : ℕ+) :
    (MaciasSpace.sigma n).Infinite ∧
      MaciasSpace.sigma n =
        ⋃ (m : ℕ) (hm : 1 ≤ m ∧ m ≤ n ∧ Nat.Coprime m n),
          MaciasSpace.arithProg ⟨m, hm.1⟩ n :=
  ⟨MaciasSpace.sigma_infinite n, MaciasSpace.sigma_eq_biUnion_arithProg n⟩

/-- For every prime `p`, the complement of `MaciasSpace.sigma p` is `mulSet p`. -/
theorem thpreli_part4 {p : ℕ+} (hp : (p : ℕ).Prime) :
    (MaciasSpace.sigma p)ᶜ = mulSet p :=
  compl_sigma_prime hp

/-- The singleton `{MaciasSpace.ofNat 1}` is dense in `MaciasSpace`, and its closure is `Set.univ`.
-/
theorem thpreli_part5 :
    Dense ({MaciasSpace.ofNat 1} : Set MaciasSpace) ∧
      closure ({MaciasSpace.ofNat 1} : Set MaciasSpace) = Set.univ :=
  ⟨dense_singleton_one, closure_singleton_one⟩

/-- For `1 < n`, the closure of `{⟨n⟩}` in `MaciasSpace` equals both the intersection of the
prime-multiple sets over prime factors of `n` and the multiple set of the radical of `n`. -/
theorem thpreli_part6 {n : ℕ+} (hn : 1 < n) :
    closure ({⟨n⟩} : Set MaciasSpace) =
        (⋂ (p : ℕ) (hp : p ∈ (n : ℕ).primeFactors),
          mulSet ⟨p, (Nat.prime_of_mem_primeFactors hp).pos⟩) ∧
      closure ({⟨n⟩} : Set MaciasSpace) =
        mulSet ⟨∏ p ∈ (n : ℕ).primeFactors, p,
          Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos⟩ :=
  ⟨closure_singleton_eq_biInter_primeFactors hn,
    closure_singleton_eq_mulSet_prod_primeFactors hn⟩

/-- Singleton closures in `MaciasSpace` convert multiplication into binary intersection and are
invariant under raising the generator to any positive power. -/
theorem thpreli_part7 (n m α : ℕ+) :
    closure ({⟨n * m⟩} : Set MaciasSpace) =
        closure ({⟨n⟩} : Set MaciasSpace) ∩ closure ({⟨m⟩} : Set MaciasSpace) ∧
      closure ({⟨n ^ (α : ℕ)⟩} : Set MaciasSpace) = closure ({⟨n⟩} : Set MaciasSpace) :=
  ⟨MaciasSpace.closure_singleton_mul ⟨n⟩ ⟨m⟩, closure_singleton_pow n α⟩

/-- Combined summary of the topological, arithmetic-progression, and singleton-closure properties of
`MaciasSpace`. -/
theorem thpreli :
    (IrreducibleSpace MaciasSpace ∧ UltraconnectedSpace MaciasSpace) ∧
      (∀ n m α : ℕ+,
        MaciasSpace.sigma (n * m) =
            MaciasSpace.sigma n ∩ MaciasSpace.sigma m ∧
          MaciasSpace.sigma (n ^ (α : ℕ)) = MaciasSpace.sigma n) ∧
      (∀ n : ℕ+,
        (MaciasSpace.sigma n).Infinite ∧
          MaciasSpace.sigma n =
            ⋃ (m : ℕ) (hm : 1 ≤ m ∧ m ≤ n ∧ Nat.Coprime m n),
              MaciasSpace.arithProg ⟨m, hm.1⟩ n) ∧
      (∀ {p : ℕ+}, (p : ℕ).Prime → (MaciasSpace.sigma p)ᶜ = mulSet p) ∧
      (Dense ({MaciasSpace.ofNat 1} : Set MaciasSpace) ∧
        closure ({MaciasSpace.ofNat 1} : Set MaciasSpace) = Set.univ) ∧
      (∀ {n : ℕ+}, 1 < n →
        closure ({⟨n⟩} : Set MaciasSpace) =
            (⋂ (p : ℕ) (hp : p ∈ (n : ℕ).primeFactors),
              mulSet ⟨p, (Nat.prime_of_mem_primeFactors hp).pos⟩) ∧
          closure ({⟨n⟩} : Set MaciasSpace) =
            mulSet ⟨∏ p ∈ (n : ℕ).primeFactors, p,
              Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos⟩) ∧
      (∀ n m α : ℕ+,
        closure ({⟨n * m⟩} : Set MaciasSpace) =
            closure ({⟨n⟩} : Set MaciasSpace) ∩ closure ({⟨m⟩} : Set MaciasSpace) ∧
          closure ({⟨n ^ (α : ℕ)⟩} : Set MaciasSpace) = closure ({⟨n⟩} : Set MaciasSpace)) :=
  ⟨thpreli_part1, thpreli_part2, thpreli_part3, @thpreli_part4,
    thpreli_part5, @thpreli_part6, thpreli_part7⟩

/-! ### Section 3: Non-Rigidity of `MaciasSpace` -/

/-- The transposition on `MaciasSpace` swapping `2` and `4` while fixing all other points. -/
def swapTwoFourFun (x : MaciasSpace) : MaciasSpace :=
  if x = MaciasSpace.ofNat 2 then MaciasSpace.ofNat 4
  else if x = MaciasSpace.ofNat 4 then MaciasSpace.ofNat 2
  else x

/-- Definitional unfolding of `swapTwoFourFun`. -/
theorem swapTwoFourFun_def (x : MaciasSpace) :
    swapTwoFourFun x =
      if x = MaciasSpace.ofNat 2 then MaciasSpace.ofNat 4
      else if x = MaciasSpace.ofNat 4 then MaciasSpace.ofNat 2
      else x :=
  rfl

/-- `swapTwoFourFun` maps `2` to `4`. -/
@[simp]
theorem swapTwoFourFun_two :
    swapTwoFourFun (MaciasSpace.ofNat 2) = MaciasSpace.ofNat 4 := by
  rw [swapTwoFourFun_def]
  simp

/-- `swapTwoFourFun` maps `4` to `2`. -/
@[simp]
theorem swapTwoFourFun_four :
    swapTwoFourFun (MaciasSpace.ofNat 4) = MaciasSpace.ofNat 2 := by
  rw [swapTwoFourFun_def]
  have h42 : MaciasSpace.ofNat 4 ≠ MaciasSpace.ofNat 2 := by decide
  simp [h42]

/-- `swapTwoFourFun` fixes every point of `MaciasSpace` distinct from `2` and `4`. -/
@[simp]
theorem swapTwoFourFun_of_ne {x : MaciasSpace}
    (h2 : x ≠ MaciasSpace.ofNat 2) (h4 : x ≠ MaciasSpace.ofNat 4) :
    swapTwoFourFun x = x := by
  rw [swapTwoFourFun_def]
  simp [h2, h4]

/-- `swapTwoFourFun` is an involution on `MaciasSpace`. -/
@[simp]
theorem swapTwoFourFun_involutive : Function.Involutive swapTwoFourFun := by
  intro x
  by_cases h2 : x = MaciasSpace.ofNat 2
  · subst h2
    simp
  · by_cases h4 : x = MaciasSpace.ofNat 4
    · subst h4
      simp
    · simp [h2, h4]

/-- The bijection `MaciasSpace ≃ MaciasSpace` induced by `swapTwoFourFun`. -/
def swapTwoFourEquiv : MaciasSpace ≃ MaciasSpace where
  toFun := swapTwoFourFun
  invFun := swapTwoFourFun
  left_inv := swapTwoFourFun_involutive
  right_inv := swapTwoFourFun_involutive

/-- Evaluation of `swapTwoFourEquiv`. -/
@[simp]
theorem swapTwoFourEquiv_apply (x : MaciasSpace) :
    swapTwoFourEquiv x = swapTwoFourFun x :=
  rfl

/-- Evaluation of `swapTwoFourEquiv.symm`. -/
@[simp]
theorem swapTwoFourEquiv_symm_apply (x : MaciasSpace) :
    swapTwoFourEquiv.symm x = swapTwoFourFun x :=
  rfl

private lemma preimage_swapTwoFourFun_sigma (k : ℕ+) :
    swapTwoFourFun ⁻¹' MaciasSpace.sigma k = MaciasSpace.sigma k := by
  ext x
  simp only [mem_preimage, MaciasSpace.mem_sigma_iff]
  have h24 : Nat.Coprime (k : ℕ) 4 ↔ Nat.Coprime (k : ℕ) 2 := by
    simpa [Nat.coprime_comm] using (Nat.coprime_pow_left_iff (by decide : 0 < 2) 2 (k : ℕ))
  by_cases h2 : x = MaciasSpace.ofNat 2
  · subst h2
    simpa using h24
  · by_cases h4 : x = MaciasSpace.ofNat 4
    · subst h4
      simpa using h24.symm
    · simp [h2, h4]

private lemma continuous_swapTwoFourFun : Continuous swapTwoFourFun := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨k, hfxk, hkU⟩ := MaciasSpace.exists_sigma_subset hU hx
  refine ⟨MaciasSpace.sigma k, ?_, MaciasSpace.isOpen_sigma k, ?_⟩
  · rw [← preimage_swapTwoFourFun_sigma k]
    exact preimage_mono hkU
  · rw [← preimage_swapTwoFourFun_sigma k]
    exact hfxk

/-- The non-trivial self-homeomorphism of `MaciasSpace` swapping `2` and `4`. -/
def swapTwoFour : MaciasSpace ≃ₜ MaciasSpace where
  toEquiv := swapTwoFourEquiv
  continuous_toFun := by exact continuous_swapTwoFourFun
  continuous_invFun := by exact continuous_swapTwoFourFun

/-- Evaluation of `swapTwoFour`. -/
@[simp]
theorem swapTwoFour_apply (x : MaciasSpace) :
    swapTwoFour x = swapTwoFourFun x :=
  rfl

/-- Evaluation of `swapTwoFour.symm`. -/
theorem swapTwoFour_symm_apply (x : MaciasSpace) :
    swapTwoFour.symm x = swapTwoFourFun x :=
  rfl

/-- `swapTwoFour` is not the identity homeomorphism on `MaciasSpace`. -/
theorem swapTwoFour_ne_refl : swapTwoFour ≠ Homeomorph.refl MaciasSpace := by
  intro h
  have h2 : swapTwoFour (MaciasSpace.ofNat 2) = Homeomorph.refl MaciasSpace (MaciasSpace.ofNat 2) :=
    DFunLike.congr_fun h (MaciasSpace.ofNat 2)
  simp only [swapTwoFour_apply, swapTwoFourFun_two, Homeomorph.refl_apply] at h2
  exact absurd h2 (by decide)

/-- The Macías space is not topologically rigid. -/
theorem not_isTopologicallyRigid_maciasSpace :
    ¬ TopologicalSpace.IsTopologicallyRigid MaciasSpace := by
  rw [TopologicalSpace.isTopologicallyRigid_iff]
  push Not
  exact ⟨swapTwoFour, swapTwoFour_ne_refl⟩

/-! ### Section 3: First Structural Properties of Self-Homeomorphisms -/

private lemma homeomorph_closure_singleton (h : MaciasSpace ≃ₜ MaciasSpace) (x : MaciasSpace) :
    closure ({h x} : Set MaciasSpace) = h '' closure ({x} : Set MaciasSpace) := by
  rw [← Set.image_singleton, ← h.image_closure]

private lemma eq_pnat_pow_of_forall_prime_dvd {a p : ℕ+} (ha1 : a ≠ 1)
    (hp : (p : ℕ).Prime)
    (h : ∀ r : ℕ, r.Prime → r ∣ (a : ℕ) → r = (p : ℕ)) :
    ∃ γ : ℕ+, a = p ^ (γ : ℕ) := by
  have ha_ne1 : (a : ℕ) ≠ 1 := fun h1 ↦ ha1 (PNat.eq h1)
  have hsupp : (a : ℕ).primeFactors = {(p : ℕ)} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨?_, fun r hr ↦ h r (Nat.prime_of_mem_primeFactors hr)
      (Nat.dvd_of_mem_primeFactors hr)⟩
    obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd ha_ne1
    obtain rfl : r = (p : ℕ) := h r hr hra
    exact Nat.mem_primeFactors.mpr ⟨hr, hra, a.ne_zero⟩
  let k : ℕ := (a : ℕ).factorization (p : ℕ)
  have hf : (a : ℕ).factorization = Finsupp.single (p : ℕ) k := by
    ext q
    by_cases hq : q = (p : ℕ)
    · subst hq
      simp [k]
    · have hq_not : q ∉ (a : ℕ).factorization.support := by
        rw [Nat.support_factorization, hsupp]
        simp [hq]
      simp [Finsupp.notMem_support_iff.mp hq_not, hq]
  have hfac_eq : ((p : ℕ) ^ k).factorization = (a : ℕ).factorization := by
    rw [Nat.factorization_pow, hp.factorization, Finsupp.smul_single, smul_eq_mul, mul_one, hf]
  have hpow : (p : ℕ) ^ k = (a : ℕ) :=
    Nat.eq_of_factorization_eq (pow_ne_zero k hp.ne_zero) a.ne_zero
      (DFunLike.congr_fun hfac_eq)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
    ha_ne1 (by rw [← hpow, hk0, pow_zero])
  refine ⟨⟨k, hk_pos⟩, PNat.eq ?_⟩
  rw [PNat.pow_coe]
  exact hpow.symm

/-- Every self-homeomorphism of `MaciasSpace` fixes `MaciasSpace.ofNat 1`. -/
theorem homeomorph_apply_one (h : MaciasSpace ≃ₜ MaciasSpace) :
    h (MaciasSpace.ofNat 1) = MaciasSpace.ofNat 1 := by
  by_contra hne
  let n : ℕ+ := (h (MaciasSpace.ofNat 1)).val
  have hn1 : n ≠ 1 := fun hn ↦ hne (MaciasSpace.ext hn)
  have hn_gt : 1 < n := lt_of_le_of_ne (one_le : 1 ≤ n) (Ne.symm hn1)
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (fun h1 ↦ hn1 (PNat.eq h1))
  have hmem_pf : p ∈ (n : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, n.ne_zero⟩
  have hcl_univ : closure ({⟨n⟩} : Set MaciasSpace) = Set.univ := by
    have h1_eq : (⟨n⟩ : MaciasSpace) = h (MaciasSpace.ofNat 1) := rfl
    rw [h1_eq, homeomorph_closure_singleton, closure_singleton_one,
      Set.image_univ, h.surjective.range_eq]
  have h1_mem : MaciasSpace.ofNat 1 ∈ closure ({⟨n⟩} : Set MaciasSpace) := by
    rw [hcl_univ]
    exact Set.mem_univ _
  rw [closure_singleton_eq_biInter_primeFactors hn_gt] at h1_mem
  have h1_mul := Set.mem_iInter₂.mp h1_mem p hmem_pf
  have hdvd : p ∣ 1 :=
    (mem_mulSet_iff (n := ⟨p, hp.pos⟩) (x := MaciasSpace.ofNat 1)).mp h1_mul
  exact hp.not_dvd_one hdvd

/-- Every self-homeomorphism `h` of `MaciasSpace` satisfies
`closure {h ⟨n * m⟩} = closure {⟨(h ⟨n⟩).val * (h ⟨m⟩).val⟩}` for all `n, m : ℕ+`. -/
theorem closure_singleton_homeomorph_mul (h : MaciasSpace ≃ₜ MaciasSpace) (n m : ℕ+) :
    closure ({h ⟨n * m⟩} : Set MaciasSpace) =
      closure ({⟨(h ⟨n⟩).val * (h ⟨m⟩).val⟩} : Set MaciasSpace) := by
  rw [homeomorph_closure_singleton,
    show (⟨n * m⟩ : MaciasSpace) = ⟨n⟩ * ⟨m⟩ from rfl,
    MaciasSpace.closure_singleton_mul ⟨n⟩ ⟨m⟩,
    Set.image_inter h.injective, ← homeomorph_closure_singleton, ← homeomorph_closure_singleton]
  have hn : h ⟨n⟩ = ⟨(h ⟨n⟩).val⟩ := rfl
  have hm : h ⟨m⟩ = ⟨(h ⟨m⟩).val⟩ := rfl
  rw [hn, hm, ← MaciasSpace.closure_singleton_mul ⟨(h ⟨n⟩).val⟩ ⟨(h ⟨m⟩).val⟩]
  rfl

/-- For every self-homeomorphism `h : MaciasSpace ≃ₜ MaciasSpace` and every prime `p : ℕ+`, there
exist positive integers `γ` and `α` such that `h ⟨p ^ γ⟩` has prime underlying value and
`h ⟨p⟩ = ⟨(h ⟨p ^ γ⟩).val ^ α⟩`. -/
theorem homeomorph_prime_eq_pow_prime (h : MaciasSpace ≃ₜ MaciasSpace) {p : ℕ+}
    (hp : (p : ℕ).Prime) :
    ∃ γ α : ℕ+,
      (h ⟨p ^ (γ : ℕ)⟩).natVal.Prime ∧
        h ⟨p⟩ = ⟨(h ⟨p ^ (γ : ℕ)⟩).val ^ (α : ℕ)⟩ := by
  let y : ℕ+ := (h ⟨p⟩).val
  have hy1 : y ≠ 1 := by
    intro hy
    have hp1 : (⟨p⟩ : MaciasSpace) = MaciasSpace.ofNat 1 :=
      h.injective ((MaciasSpace.ext hy).trans (homeomorph_apply_one h).symm)
    have hp_eq : (p : ℕ) = 1 := congrArg MaciasSpace.natVal hp1
    exact hp.ne_one hp_eq
  have hex_pow : ∀ {q : ℕ} (hq : q.Prime), q ∣ (y : ℕ) →
      ∃ γ : ℕ+, h ⟨p ^ (γ : ℕ)⟩ = ⟨⟨q, hq.pos⟩⟩ := by
    intro q hq hqy
    let q_pnat : ℕ+ := ⟨q, hq.pos⟩
    obtain ⟨a_mac, ha_mac⟩ := h.surjective (⟨q_pnat⟩ : MaciasSpace)
    let a : ℕ+ := a_mac.val
    have ha : h ⟨a⟩ = ⟨q_pnat⟩ := ha_mac
    have ha1 : a ≠ 1 := by
      intro ha_eq
      have hq1 : (⟨q_pnat⟩ : MaciasSpace) = MaciasSpace.ofNat 1 := by
        rw [← ha, show (⟨a⟩ : MaciasSpace) = MaciasSpace.ofNat 1 from MaciasSpace.ext ha_eq,
          homeomorph_apply_one h]
      exact hq.ne_one (congrArg MaciasSpace.natVal hq1)
    have hsub_yq : closure ({⟨y⟩} : Set MaciasSpace) ⊆
        closure ({⟨q_pnat⟩} : Set MaciasSpace) := by
      rw [closure_singleton_prime (p := q_pnat) hq]
      intro ⟨z⟩ hz
      rw [mem_mulSet_iff, MaciasSpace.natVal_mk]
      exact MaciasSpace.mem_closure_singleton_iff.mp hz q hq hqy
    have hsub_pa : closure ({⟨p⟩} : Set MaciasSpace) ⊆
        closure ({⟨a⟩} : Set MaciasSpace) := by
      intro x hx
      have hx_im : h x ∈ h '' closure ({⟨a⟩} : Set MaciasSpace) := by
        rw [← homeomorph_closure_singleton, ha]
        apply hsub_yq
        rw [show (⟨y⟩ : MaciasSpace) = h ⟨p⟩ from rfl, homeomorph_closure_singleton]
        exact Set.mem_image_of_mem h hx
      obtain ⟨x', hx', hxx'⟩ := hx_im
      exact h.injective hxx' ▸ hx'
    have hp_mem : (⟨p⟩ : MaciasSpace) ∈ closure ({⟨a⟩} : Set MaciasSpace) :=
      hsub_pa (subset_closure rfl)
    obtain ⟨γ, hγ⟩ := eq_pnat_pow_of_forall_prime_dvd ha1 hp fun r hr hra ↦ by
      have hrp : r ∣ (p : ℕ) := MaciasSpace.mem_closure_singleton_iff.mp hp_mem r hr hra
      exact ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
    exact ⟨γ, by rw [← hγ, ha]⟩
  obtain ⟨q₀, hq₀, hq₀y⟩ := Nat.exists_prime_and_dvd (fun h1 ↦ hy1 (PNat.eq h1))
  obtain ⟨γ, hγ⟩ := hex_pow hq₀ hq₀y
  let q₀_pnat : ℕ+ := ⟨q₀, hq₀.pos⟩
  have hq₀_prime : (h ⟨p ^ (γ : ℕ)⟩).natVal.Prime := by
    rw [hγ]
    exact hq₀
  obtain ⟨α, hα⟩ := eq_pnat_pow_of_forall_prime_dvd hy1 (p := q₀_pnat) hq₀ fun q hq hqy ↦ by
    obtain ⟨γ', hγ'⟩ := hex_pow hq hqy
    let q_pnat : ℕ+ := ⟨q, hq.pos⟩
    have hmul_eq : mulSet q_pnat = mulSet q₀_pnat := by
      rw [← closure_singleton_prime (p := q_pnat) hq, ← hγ',
        homeomorph_closure_singleton, closure_singleton_prime_pow hp γ',
        ← closure_singleton_prime_pow hp γ,
        ← homeomorph_closure_singleton, hγ,
        closure_singleton_prime (p := q₀_pnat) hq₀]
    exact congrArg PNat.val (mulSet_eq_iff.mp hmul_eq)
  refine ⟨γ, α, hq₀_prime, ?_⟩
  have hy_eq : h ⟨p⟩ = ⟨y⟩ := rfl
  rw [hy_eq, hα, hγ]

/-! ### Section 3: Prime-Power Sets and Injectivity on Primes -/

/-- The set `primePowerSet x` of all points `y : MaciasSpace` whose underlying positive integer is a
positive integer power `x ^ k` (`k : ℕ+`). -/
def primePowerSet (x : ℕ+) : Set MaciasSpace :=
  {y | ∃ k : ℕ+, y.val = x ^ (k : ℕ)}

/-- Definitional unfolding of `primePowerSet`. -/
theorem primePowerSet_def (x : ℕ+) :
    primePowerSet x = {y | ∃ k : ℕ+, y.val = x ^ (k : ℕ)} :=
  rfl

/-- Membership characterization for `primePowerSet`. -/
@[simp, grind =]
theorem mem_primePowerSet_iff {x : ℕ+} {y : MaciasSpace} :
    y ∈ primePowerSet x ↔ ∃ k : ℕ+, y.val = x ^ (k : ℕ) :=
  Iff.rfl

/-- For a self-homeomorphism `h : MaciasSpace ≃ₜ MaciasSpace` and a prime `p : ℕ+`, any two prime
images `h ⟨p ^ γ₁⟩` and `h ⟨p ^ γ₂⟩` are equal. -/
theorem homeomorph_prime_unique (h : MaciasSpace ≃ₜ MaciasSpace) {p γ₁ γ₂ : ℕ+}
    (hp : (p : ℕ).Prime)
    (hq₁ : (h ⟨p ^ (γ₁ : ℕ)⟩).natVal.Prime)
    (hq₂ : (h ⟨p ^ (γ₂ : ℕ)⟩).natVal.Prime) :
    h ⟨p ^ (γ₁ : ℕ)⟩ = h ⟨p ^ (γ₂ : ℕ)⟩ := by
  let q₁ : ℕ+ := (h ⟨p ^ (γ₁ : ℕ)⟩).val
  let q₂ : ℕ+ := (h ⟨p ^ (γ₂ : ℕ)⟩).val
  have hq₁_eq : h ⟨p ^ (γ₁ : ℕ)⟩ = ⟨q₁⟩ := rfl
  have hq₂_eq : h ⟨p ^ (γ₂ : ℕ)⟩ = ⟨q₂⟩ := rfl
  have hmul_eq : mulSet q₁ = mulSet q₂ := by
    rw [← closure_singleton_prime hq₁, ← hq₁_eq, homeomorph_closure_singleton,
      closure_singleton_prime_pow hp γ₁,
      ← closure_singleton_prime_pow hp γ₂,
      ← homeomorph_closure_singleton, hq₂_eq, closure_singleton_prime hq₂]
  exact MaciasSpace.ext (mulSet_eq_iff.mp hmul_eq)

/-- For a self-homeomorphism `h : MaciasSpace ≃ₜ MaciasSpace`, a prime `p : ℕ+`, and `γ : ℕ+` with
`q := (h ⟨p ^ γ⟩).val` prime, every power `p ^ n` (`n : ℕ+`) is mapped by `h` to `⟨q ^ m⟩` for a
unique `m : ℕ+`. -/
theorem homeomorph_prime_pow_exists (h : MaciasSpace ≃ₜ MaciasSpace) {p γ : ℕ+}
    (hp : (p : ℕ).Prime) (hq : (h ⟨p ^ (γ : ℕ)⟩).natVal.Prime) (n : ℕ+) :
    ∃! m : ℕ+, h ⟨p ^ (n : ℕ)⟩ = ⟨(h ⟨p ^ (γ : ℕ)⟩).val ^ (m : ℕ)⟩ := by
  let q : ℕ+ := (h ⟨p ^ (γ : ℕ)⟩).val
  have hq_eq : h ⟨p ^ (γ : ℕ)⟩ = ⟨q⟩ := rfl
  let y : ℕ+ := (h ⟨p ^ (n : ℕ)⟩).val
  have hy_eq : h ⟨p ^ (n : ℕ)⟩ = ⟨y⟩ := rfl
  have hy1 : y ≠ 1 := by
    intro hy
    have hpn1 : (⟨p ^ (n : ℕ)⟩ : MaciasSpace) = MaciasSpace.ofNat 1 :=
      h.injective ((MaciasSpace.ext hy).trans (homeomorph_apply_one h).symm)
    have hpow1 : (p : ℕ) ^ (n : ℕ) = 1 := congrArg MaciasSpace.natVal hpn1
    exact absurd hpow1 (Nat.one_lt_pow n.ne_zero hp.one_lt).ne'
  have hcl_y : closure ({⟨y⟩} : Set MaciasSpace) = mulSet q := by
    rw [← hy_eq, homeomorph_closure_singleton, closure_singleton_prime_pow hp n,
      ← closure_singleton_prime_pow hp γ, ← homeomorph_closure_singleton,
      hq_eq, closure_singleton_prime hq]
  obtain ⟨m, hm⟩ := eq_pnat_pow_of_forall_prime_dvd hy1 hq fun r hr hry ↦ by
    have hq_cl : (⟨q⟩ : MaciasSpace) ∈ closure ({⟨y⟩} : Set MaciasSpace) := by
      rw [hcl_y]
      simp
    rw [closure_singleton_eq_biInter_primeFactors
      (lt_of_le_of_ne (one_le : 1 ≤ y) (Ne.symm hy1))] at hq_cl
    have hq_mem := Set.mem_iInter₂.mp hq_cl r
      (Nat.mem_primeFactors.mpr ⟨hr, hry, y.ne_zero⟩)
    have hdvd : r ∣ (q : ℕ) :=
      (mem_mulSet_iff (n := ⟨r, hr.pos⟩) (x := (⟨q⟩ : MaciasSpace))).mp hq_mem
    exact ((Nat.dvd_prime hq).mp hdvd).resolve_left hr.ne_one
  refine ⟨m, ?_, fun m' hm' ↦ ?_⟩
  · rw [hy_eq, hm]
  · have hm_eq : (⟨q ^ (m' : ℕ)⟩ : MaciasSpace) = ⟨q ^ (m : ℕ)⟩ := by
      rw [← hm', hy_eq, hm]
    have hpow_eq : (q : ℕ) ^ (m' : ℕ) = (q : ℕ) ^ (m : ℕ) :=
      congrArg MaciasSpace.natVal hm_eq
    exact PNat.eq (Nat.pow_right_injective hq.one_lt hpow_eq)

/-- If `h : MaciasSpace ≃ₜ MaciasSpace` maps a prime `p'` into the prime powers of
`(h ⟨p ^ γ⟩).val`, then `p' = p`. -/
theorem homeomorph_prime_inj (h : MaciasSpace ≃ₜ MaciasSpace) {p p' γ l : ℕ+}
    (hp : (p : ℕ).Prime) (hp' : (p' : ℕ).Prime)
    (hq : (h ⟨p ^ (γ : ℕ)⟩).natVal.Prime)
    (heq : h ⟨p'⟩ = ⟨(h ⟨p ^ (γ : ℕ)⟩).val ^ (l : ℕ)⟩) :
    p' = p := by
  let q : ℕ+ := (h ⟨p ^ (γ : ℕ)⟩).val
  have hq_eq : h ⟨p ^ (γ : ℕ)⟩ = ⟨q⟩ := rfl
  have him : h '' mulSet p' = h '' mulSet p := by
    rw [← closure_singleton_prime hp', ← homeomorph_closure_singleton, heq,
      closure_singleton_prime_pow hq l, ← closure_singleton_prime hq,
      ← hq_eq, homeomorph_closure_singleton, closure_singleton_prime_pow hp γ]
  exact mulSet_eq_iff.mp ((Set.image_injective.mpr h.injective) him)

/-- For a self-homeomorphism `h : MaciasSpace ≃ₜ MaciasSpace` and a prime `p : ℕ+`, the image of
`primePowerSet p` under `h` is `primePowerSet (h ⟨p ^ γ⟩).val`. -/
theorem homeomorph_image_primePowerSet (h : MaciasSpace ≃ₜ MaciasSpace) {p γ : ℕ+}
    (hp : (p : ℕ).Prime) (hq : (h ⟨p ^ (γ : ℕ)⟩).natVal.Prime) :
    h '' primePowerSet p = primePowerSet (h ⟨p ^ (γ : ℕ)⟩).val := by
  let q : ℕ+ := (h ⟨p ^ (γ : ℕ)⟩).val
  have hq_eq : h ⟨p ^ (γ : ℕ)⟩ = ⟨q⟩ := rfl
  ext y
  simp only [Set.mem_image, mem_primePowerSet_iff]
  constructor
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    obtain ⟨m, hm, _⟩ := homeomorph_prime_pow_exists h hp hq n
    refine ⟨m, ?_⟩
    rw [show x = ⟨p ^ (n : ℕ)⟩ from MaciasSpace.ext hn, hm]
  · rintro ⟨a, ha⟩
    obtain ⟨γ', α', hp', hsymm_q⟩ := homeomorph_prime_eq_pow_prime h.symm hq
    let p' : ℕ+ := (h.symm ⟨q ^ (γ' : ℕ)⟩).val
    have hp'_eq_p : p' = p := by
      have hpow_eq : (⟨p ^ (γ : ℕ)⟩ : MaciasSpace) = ⟨p' ^ (α' : ℕ)⟩ := by
        calc
          (⟨p ^ (γ : ℕ)⟩ : MaciasSpace) = h.symm (h ⟨p ^ (γ : ℕ)⟩) := (h.symm_apply_apply _).symm
          _ = h.symm ⟨q⟩ := by rw [hq_eq]
          _ = ⟨p' ^ (α' : ℕ)⟩ := hsymm_q
      have hnat_pow : (p : ℕ) ^ (γ : ℕ) = (p' : ℕ) ^ (α' : ℕ) :=
        congrArg MaciasSpace.natVal hpow_eq
      have hdvd_pow : (p' : ℕ) ∣ (p : ℕ) ^ (γ : ℕ) := by
        rw [hnat_pow]
        exact dvd_pow_self (p' : ℕ) α'.ne_zero
      exact PNat.eq (((Nat.dvd_prime hp).mp (hp'.dvd_of_dvd_pow hdvd_pow)).resolve_left hp'.ne_one)
    obtain ⟨b, hb, _⟩ := homeomorph_prime_pow_exists h.symm hq hp' a
    refine ⟨⟨p ^ (b : ℕ)⟩, ⟨b, rfl⟩, ?_⟩
    have hy_eq : y = ⟨q ^ (a : ℕ)⟩ := MaciasSpace.ext ha
    have hb' : h.symm ⟨q ^ (a : ℕ)⟩ = ⟨p' ^ (b : ℕ)⟩ := hb
    rw [hy_eq, ← hp'_eq_p, ← hb', h.apply_symm_apply]

end Papers.arxiv_2411_06661

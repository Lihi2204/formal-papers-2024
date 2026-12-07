module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v2),
   https://arxiv.org/abs/2403.12195v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12195.Arithmetic

import PaperLib.NumberTheory.Prime.ShortIntervalGaps
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Dusart-Based Proof of Theorem 4 (`arXiv:2403.12195v2`)

Faithfully formalizes the paper's proof of Theorem 4 (`results.tex:305-413`) via Dusart's
short-interval prime bound (`results.tex:392-398`, `prop:dusar`), alongside the unconditional
standard-axioms proof `Arithmetic.finite_admitsPerfectPacking_of_gamma_eq`:
- `dusart_exists_prime_gt_of_gt_3275`: `prop:dusar` (`3275 < n` implies a prime `p` with
  `n < p ≤ n * (1 + 1 / (2 * (Real.log n) ^ 2))`), proved for `3276 ≤ n < 396738` by a
  verified 1,246-prime chain (`dusartChunk0..19`) using `primorial631` GCD primality and 7
  logarithm-bound bands, and for `396738 ≤ n` from `Nat.dusart_exists_prime_Ioc` (an
  allowlisted `@[megatheorem_corollary]` of `Nat.dusart_exists_prime_Icc`).
- `card_primes_Ioc_ge_of_dusart`: `(c + 1)`-fold iteration of `prop:dusar` (`results.tex:399-403`).
- `finite_admitsPerfectPacking_of_gamma_eq_via_dusart`: paper's proof of Theorem 4 combining
  `card_primes_Ioc_ge_of_dusart`, `real_claim_one_four`, and
  `not_admitsPerfectPacking_of_small_gap`.

## Source correspondence

- `results.tex` (lines 392--413): `prop:dusar` and the proof of
  Theorem 4.

## Implementation note

`results.tex` (line 395) cites Dusart's 1998 thesis (`dusar1998`) for the bound
$n < p \le n(1 + 1/(2\ln^2 n))$ on all $n > 3275$. Because the allowlisted pillar
`Nat.dusart_exists_prime_Icc` (and its corollary `Nat.dusart_exists_prime_Ioc`) establishes the
stronger interval $(x, x(1 + 1/(25\ln^2 x))]$ from `396738 ≤ x` onward, `Dusart.lean` bridges
`3275 < n < 396738` directly from the verified 1,246-prime chain `dusartChunk0..19`
(`3299..397763`).
-/

public section

namespace Papers.arxiv_2403_12195

open Filter
open scoped Topology

private def smallPrimes631 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,
   127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,
   251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,
   389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,
   541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631]

private def bandDenom (x : ℕ) : ℕ :=
  if x < 4400 then 141
  else if x < 7000 then 158
  else if x < 14000 then 183
  else if x < 30000 then 213
  else if x < 70000 then 250
  else if x < 170000 then 292
  else 335

private lemma bandDenom_mono {a b : ℕ} (hab : a ≤ b) : bandDenom a ≤ bandDenom b := by
  simp only [bandDenom]; split_ifs <;> omega

private lemma bandDenom_pos (x : ℕ) : 0 < bandDenom x := by
  simp only [bandDenom]; split_ifs <;> omega

private def checkRangeNat (start : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, P => P start && checkRangeNat (start + 1) k P

private lemma checkRangeNat_spec (start len : ℕ) (P : ℕ → Bool)
    (h : checkRangeNat start len P = true) {i : ℕ} (hlo : start ≤ i) (hhi : i < start + len) :
    P i = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRangeNat, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (start + 1) h.2 hlt (by omega)

private def primorial631 : ℕ := smallPrimes631.foldl (· * ·) 1

private lemma dvd_foldl_mul (L : List ℕ) (acc q : ℕ) (hq : q ∈ L) :
    q ∣ L.foldl (· * ·) acc := by
  induction L generalizing acc with
  | nil => cases hq
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hq with rfl | hmem
    · have h1 : ∀ (u : List ℕ) (x : ℕ), x ∣ u.foldl (· * ·) x := by
        intro u
        induction u with
        | nil => intro x; exact dvd_refl x
        | cons b v ihv =>
          intro x; simp only [List.foldl_cons]
          exact dvd_trans ⟨b, rfl⟩ (ihv (x * b))
      exact dvd_trans (dvd_mul_left q acc) (h1 t (acc * q))
    · exact ih (acc * a) hmem

private lemma smallPrimes631_range1 :
    checkRangeNat 2 160 (fun x ↦
      decide (x ∈ smallPrimes631) || smallPrimes631.any fun q ↦ decide (q < x ∧ q ∣ x)) =
      true := by
  decide

private lemma smallPrimes631_range2 :
    checkRangeNat 162 160 (fun x ↦
      decide (x ∈ smallPrimes631) || smallPrimes631.any fun q ↦ decide (q < x ∧ q ∣ x)) =
      true := by
  decide

private lemma smallPrimes631_range3 :
    checkRangeNat 322 160 (fun x ↦
      decide (x ∈ smallPrimes631) || smallPrimes631.any fun q ↦ decide (q < x ∧ q ∣ x)) =
      true := by
  decide

private lemma smallPrimes631_range4 :
    checkRangeNat 482 150 (fun x ↦
      decide (x ∈ smallPrimes631) || smallPrimes631.any fun q ↦ decide (q < x ∧ q ∣ x)) =
      true := by
  decide

private lemma smallPrimes631_complete (d : ℕ) (hd2 : 2 ≤ d) (hd631 : d ≤ 631) (hdp : d.Prime) :
    d ∈ smallPrimes631 := by
  have h1 : decide (d ∈ smallPrimes631) ||
      smallPrimes631.any (fun q ↦ decide (q < d ∧ q ∣ d)) = true := by
    by_cases h162 : d < 162
    · exact checkRangeNat_spec 2 160 _ smallPrimes631_range1 hd2 h162
    · by_cases h322 : d < 322
      · exact checkRangeNat_spec 162 160 _ smallPrimes631_range2 (by omega) h322
      · by_cases h482 : d < 482
        · exact checkRangeNat_spec 322 160 _ smallPrimes631_range3 (by omega) h482
        · exact checkRangeNat_spec 482 150 _ smallPrimes631_range4 (by omega) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
  rcases h1 with h | ⟨q, hq, hqlt, hqd⟩
  · exact h
  · have hq2 : 2 ≤ q := by
      have hall : smallPrimes631.all (fun y ↦ decide (2 ≤ y)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall q hq)
    rcases hdp.eq_one_or_self_of_dvd q hqd with rfl | rfl <;> omega

private lemma prime_of_coprime_primorial {p : ℕ} (hp2 : 2 ≤ p) (hp_lt : p < 632 ^ 2)
    (hgcd : Nat.gcd primorial631 p = 1) : p.Prime := by
  by_contra hnp
  let d := p.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_sq : d ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hd631 : d ≤ 631 := by nlinarith
  have hd_mem := smallPrimes631_complete d hd_prime.two_le hd631 hd_prime
  have hd_prim : d ∣ primorial631 := dvd_foldl_mul smallPrimes631 1 d hd_mem
  have hd_gcd : d ∣ Nat.gcd primorial631 p := Nat.dvd_gcd hd_prim hd_dvd
  rw [hgcd] at hd_gcd
  have hle1 : d ≤ 1 := Nat.le_of_dvd zero_lt_one hd_gcd
  exact absurd hd_prime.two_le (by omega)

private def checkPrimeChain (prev last : ℕ) : List ℕ → Bool
  | [] => decide (last ≤ prev)
  | p :: ps =>
    decide (2 ≤ p) && decide (p < 632 ^ 2) && decide (Nat.gcd primorial631 p = 1) &&
      decide (prev < p) && decide (p ≤ prev + prev / bandDenom (p - 1)) &&
      checkPrimeChain p last ps

private lemma exists_prime_in_chain {prev last n : ℕ} {ps : List ℕ}
    (hchk : checkPrimeChain prev last ps = true) (hlo : prev ≤ n) (hlt : n < last) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + n / bandDenom n := by
  induction ps generalizing prev with
  | nil =>
    simp only [checkPrimeChain, decide_eq_true_eq] at hchk
    omega
  | cons p ps ih =>
    simp only [checkPrimeChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hp2, hplt⟩, hgcd⟩, hprev_lt⟩, hstep⟩, hrest⟩ := hchk
    by_cases hnp : n < p
    · have hp_prime : p.Prime := prime_of_coprime_primorial hp2 hplt hgcd
      have hd : bandDenom n ≤ bandDenom (p - 1) := bandDenom_mono (by omega)
      have hdiv : n / bandDenom (p - 1) ≤ n / bandDenom n :=
        Nat.div_le_div_left hd (bandDenom_pos n)
      have hpdiv : prev / bandDenom (p - 1) ≤ n / bandDenom (p - 1) :=
        Nat.div_le_div_right hlo
      exact ⟨p, hp_prime, hnp, by omega⟩
    · exact ih hrest (Nat.le_of_not_lt hnp)

private def dusartChunk0 : List ℕ := [
  3299, 3319, 3331, 3347, 3361, 3373, 3391, 3413, 3433, 3457, 3469, 3491, 3511, 3533, 3557, 3581,
  3593, 3617, 3637, 3659, 3677, 3701, 3727, 3739, 3761, 3779, 3803, 3823, 3847, 3863, 3889, 3911,
  3931, 3947, 3967, 3989, 4013, 4027, 4051, 4079, 4099, 4127, 4153, 4177, 4201, 4229, 4253, 4283,
  4297, 4327, 4357, 4373, 4397, 4423, 4447, 4463, 4483, 4507, 4523, 4549, 4567, 4591, 4603, 4621]

private def dusartChunk1 : List ℕ := [
  4649, 4673, 4691, 4703, 4729, 4751, 4759, 4789, 4817, 4831, 4861, 4889, 4919, 4943, 4973, 5003,
  5023, 5051, 5081, 5113, 5119, 5147, 5179, 5209, 5237, 5261, 5281, 5309, 5333, 5351, 5381, 5413,
  5443, 5477, 5507, 5531, 5563, 5591, 5623, 5657, 5689, 5717, 5749, 5783, 5813, 5849, 5881, 5903,
  5939, 5953, 5987, 6011, 6047, 6079, 6113, 6151, 6173, 6211, 6247, 6277, 6311, 6343, 6379, 6397]

private def dusartChunk2 : List ℕ := [
  6427, 6451, 6491, 6529, 6569, 6607, 6637, 6679, 6719, 6761, 6803, 6841, 6883, 6917, 6959, 6997,
  7027, 7057, 7079, 7109, 7129, 7159, 7193, 7229, 7253, 7283, 7321, 7351, 7369, 7393, 7433, 7459,
  7499, 7537, 7577, 7607, 7643, 7681, 7717, 7759, 7793, 7829, 7867, 7907, 7949, 7963, 7993, 8017,
  8059, 8101, 8123, 8167, 8209, 8243, 8287, 8329, 8369, 8389, 8431, 8467, 8513, 8543, 8581, 8627]

private def dusartChunk3 : List ℕ := [
  8669, 8713, 8753, 8783, 8821, 8867, 8893, 8941, 8971, 9013, 9059, 9103, 9151, 9199, 9241, 9283,
  9323, 9371, 9421, 9467, 9511, 9551, 9601, 9649, 9697, 9749, 9791, 9839, 9887, 9941, 9973, 10009,
  10061, 10111, 10163, 10211, 10259, 10313, 10369, 10399, 10453, 10501, 10531, 10567, 10613,
  10667, 10723, 10781, 10837, 10891, 10949, 11003, 11059, 11119, 11177, 11213, 11273, 11329,
  11383, 11443, 11503, 11551, 11597, 11657]

private def dusartChunk4 : List ℕ := [
  11719, 11783, 11839, 11903, 11959, 12011, 12073, 12119, 12163, 12227, 12289, 12347, 12413,
  12479, 12547, 12613, 12671, 12739, 12799, 12853, 12923, 12983, 13049, 13109, 13177, 13249,
  13313, 13381, 13451, 13523, 13591, 13649, 13723, 13789, 13859, 13933, 13999, 14057, 14107,
  14173, 14221, 14281, 14347, 14411, 14461, 14519, 14563, 14629, 14683, 14747, 14813, 14879,
  14947, 15017, 15083, 15149, 15217, 15287, 15349, 15413, 15473, 15541, 15607, 15679]

private def dusartChunk5 : List ℕ := [
  15749, 15817, 15889, 15959, 16033, 16103, 16141, 16193, 16267, 16339, 16411, 16487, 16561,
  16633, 16703, 16763, 16831, 16903, 16981, 17053, 17123, 17203, 17257, 17333, 17401, 17477,
  17551, 17627, 17707, 17789, 17863, 17939, 18013, 18097, 18181, 18257, 18341, 18427, 18503,
  18587, 18671, 18757, 18839, 18919, 19001, 19087, 19163, 19249, 19333, 19423, 19507, 19597,
  19687, 19777, 19867, 19949, 20029, 20123, 20201, 20287, 20369, 20443, 20533, 20627]

private def dusartChunk6 : List ℕ := [
  20719, 20809, 20903, 21001, 21089, 21187, 21283, 21379, 21467, 21563, 21661, 21757, 21859,
  21961, 22063, 22159, 22259, 22349, 22453, 22549, 22651, 22751, 22853, 22943, 23041, 23143,
  23251, 23357, 23459, 23567, 23677, 23773, 23879, 23981, 24091, 24203, 24281, 24391, 24499,
  24611, 24709, 24821, 24923, 25037, 25153, 25261, 25373, 25471, 25589, 25703, 25819, 25939,
  26053, 26171, 26293, 26407, 26513, 26633, 26737, 26861, 26987, 27109, 27211, 27337]

private def dusartChunk7 : List ℕ := [
  27457, 27583, 27701, 27827, 27953, 28081, 28211, 28319, 28447, 28579, 28711, 28843, 28961,
  29077, 29209, 29339, 29473, 29611, 29741, 29879, 29989, 30103, 30223, 30341, 30449, 30559,
  30677, 30781, 30893, 31013, 31123, 31247, 31357, 31481, 31601, 31727, 31849, 31973, 32099,
  32213, 32341, 32467, 32587, 32717, 32843, 32971, 33091, 33223, 33353, 33479, 33601, 33721,
  33851, 33967, 34061, 34183, 34319, 34439, 34549, 34687, 34819, 34949, 35083, 35221]

private def dusartChunk8 : List ℕ := [
  35353, 35491, 35617, 35759, 35899, 36037, 36161, 36299, 36433, 36571, 36713, 36857, 37003,
  37139, 37277, 37423, 37571, 37717, 37861, 38011, 38153, 38303, 38453, 38603, 38749, 38903,
  39047, 39199, 39343, 39499, 39631, 39779, 39937, 40093, 40253, 40387, 40543, 40699, 40853,
  41011, 41161, 41299, 41453, 41617, 41777, 41941, 42101, 42257, 42409, 42577, 42743, 42901,
  43067, 43237, 43403, 43573, 43721, 43891, 44059, 44221, 44389, 44563, 44741, 44917]

private def dusartChunk9 : List ℕ := [
  45083, 45263, 45439, 45613, 45779, 45959, 46141, 46309, 46489, 46663, 46831, 47017, 47189,
  47363, 47543, 47717, 47903, 48091, 48281, 48473, 48661, 48847, 49037, 49223, 49417, 49613,
  49811, 49999, 50177, 50377, 50551, 50753, 50951, 51151, 51349, 51551, 51749, 51949, 52153,
  52361, 52567, 52769, 52973, 53173, 53381, 53593, 53791, 54001, 54217, 54421, 54631, 54833,
  55051, 55259, 55469, 55681, 55903, 56123, 56333, 56543, 56767, 56993, 57203, 57427]

private def dusartChunk10 : List ℕ := [
  57653, 57881, 58111, 58337, 58567, 58789, 59023, 59243, 59473, 59707, 59929, 60167, 60397,
  60637, 60869, 61099, 61343, 61583, 61819, 62057, 62303, 62549, 62791, 63031, 63281, 63533,
  63781, 64033, 64283, 64513, 64763, 65011, 65269, 65521, 65777, 66037, 66301, 66553, 66809,
  67073, 67339, 67607, 67867, 68113, 68371, 68639, 68909, 69163, 69439, 69709, 69959, 70183,
  70423, 70663, 70901, 71143, 71363, 71597, 71837, 72077, 72313, 72559, 72797, 73043]

private def dusartChunk11 : List ℕ := [
  73291, 73529, 73771, 74021, 74257, 74509, 74761, 75017, 75269, 75521, 75773, 76031, 76289,
  76543, 76801, 77047, 77291, 77551, 77813, 78079, 78341, 78607, 78857, 79111, 79379, 79633,
  79903, 80173, 80447, 80713, 80989, 81239, 81517, 81773, 82051, 82307, 82571, 82847, 83117,
  83401, 83663, 83939, 84223, 84509, 84793, 85081, 85369, 85661, 85933, 86209, 86501, 86783,
  87071, 87359, 87649, 87943, 88241, 88523, 88819, 89123, 89417, 89689, 89989, 90289]

private def dusartChunk12 : List ℕ := [
  90583, 90887, 91193, 91499, 91811, 92119, 92431, 92737, 93053, 93371, 93683, 93997, 94309,
  94621, 94933, 95257, 95581, 95891, 96211, 96527, 96857, 97187, 97511, 97843, 98143, 98479,
  98809, 99139, 99469, 99809, 100129, 100469, 100811, 101149, 101489, 101833, 102181, 102523,
  102871, 103217, 103567, 103919, 104243, 104597, 104953, 105277, 105619, 105977, 106331, 106693,
  107057, 107377, 107741, 108109, 108463, 108827, 109199, 109567, 109937, 110311, 110681, 111053,
  111431, 111799]

private def dusartChunk13 : List ℕ := [
  112181, 112559, 112939, 113287, 113657, 114043, 114419, 114809, 115201, 115589, 115981, 116371,
  116747, 117133, 117529, 117917, 118297, 118691, 119089, 119489, 119891, 120299, 120709, 121081,
  121493, 121909, 122323, 122741, 123143, 123553, 123973, 124367, 124783, 125207, 125627, 126047,
  126473, 126859, 127291, 127717, 128153, 128591, 129023, 129461, 129901, 130343, 130787, 131231,
  131671, 132113, 132547, 132989, 133439, 133877, 134333, 134789, 135241, 135701, 136163, 136621,
  137087, 137537, 138007, 138469]

private def dusartChunk14 : List ℕ := [
  138937, 139409, 139883, 140351, 140831, 141311, 141793, 142271, 142757, 143243, 143729, 144203,
  144671, 145139, 145633, 146117, 146617, 147107, 147607, 148091, 148579, 149087, 149579, 150091,
  150589, 151091, 151607, 152123, 152641, 153151, 153649, 154159, 154681, 155209, 155731, 156259,
  156781, 157307, 157841, 158371, 158909, 159437, 159979, 160507, 161053, 161599, 162143, 162691,
  163243, 163789, 164341, 164893, 165457, 166021, 166571, 167119, 167683, 168253, 168803, 169373,
  169951, 170447, 170953, 171449]

private def dusartChunk15 : List ℕ := [
  171947, 172441, 172933, 173431, 173933, 174443, 174959, 175481, 175993, 176509, 177019, 177539,
  178067, 178597, 179119, 179651, 180181, 180701, 181219, 181759, 182297, 182839, 183383, 183919,
  184463, 184999, 185551, 186103, 186653, 187193, 187751, 188311, 188869, 189421, 189983, 190543,
  191099, 191669, 192239, 192811, 193381, 193957, 194527, 195103, 195677, 196247, 196831, 197389,
  197971, 198553, 199109, 199697, 200293, 200881, 201473, 202067, 202667, 203249, 203843, 204443,
  205043, 205651, 206263, 206827]

private def dusartChunk16 : List ℕ := [
  207443, 208057, 208673, 209269, 209887, 210499, 211097, 211727, 212353, 212981, 213613, 214243,
  214867, 215507, 216149, 216791, 217429, 218077, 218723, 219371, 220021, 220673, 221327, 221987,
  222647, 223303, 223969, 224633, 225299, 225961, 226631, 227303, 227977, 228647, 229321, 230003,
  230683, 231367, 232051, 232741, 233423, 234103, 234799, 235493, 236167, 236869, 237571, 238267,
  238967, 239671, 240379, 241093, 241811, 242521, 243239, 243953, 244669, 245389, 246121, 246839,
  247553, 248291, 249017, 249749]

private def dusartChunk17 : List ℕ := [
  250489, 251233, 251971, 252713, 253447, 254197, 254941, 255679, 256441, 257189, 257953, 258721,
  259459, 260231, 260999, 261773, 262553, 263323, 264101, 264889, 265621, 266411, 267203, 267961,
  268759, 269561, 270343, 271129, 271927, 272737, 273551, 274361, 275167, 275987, 276781, 277603,
  278413, 279221, 280037, 280871, 281683, 282493, 283303, 284131, 284969, 285781, 286633, 287449,
  288307, 289151, 290011, 290869, 291727, 292577, 293441, 294313, 295187, 296047, 296929, 297811,
  298693, 299569, 300463, 301349]

private def dusartChunk18 : List ℕ := [
  302227, 303119, 304021, 304907, 305803, 306707, 307609, 308527, 309437, 310357, 311279, 312203,
  313133, 314063, 314989, 315907, 316847, 317789, 318737, 319687, 320627, 321577, 322523, 323473,
  324437, 325379, 326323, 327289, 328249, 329209, 330167, 331147, 332117, 333107, 334099, 335089,
  336079, 337081, 338033, 339023, 340031, 341041, 342059, 343073, 344083, 345109, 346139, 347167,
  348191, 349211, 350249, 351293, 352333, 353359, 354401, 355457, 356509, 357571, 358637, 359701,
  360769, 361843, 362911, 363989]

private def dusartChunk19 : List ℕ := [
  365069, 366139, 367231, 368327, 369419, 370511, 371617, 372719, 373823, 374929, 376039, 377147,
  378269, 379397, 380503, 381637, 382769, 383909, 385039, 386173, 387313, 388459, 389591, 390751,
  391907, 393073, 394241, 395407, 396581, 397763]

private lemma dusartChunk0_ok : checkPrimeChain 3276 4621 dusartChunk0 = true := by decide
private lemma dusartChunk1_ok : checkPrimeChain 4621 6397 dusartChunk1 = true := by decide
private lemma dusartChunk2_ok : checkPrimeChain 6397 8627 dusartChunk2 = true := by decide
private lemma dusartChunk3_ok : checkPrimeChain 8627 11657 dusartChunk3 = true := by decide
private lemma dusartChunk4_ok : checkPrimeChain 11657 15679 dusartChunk4 = true := by decide
private lemma dusartChunk5_ok : checkPrimeChain 15679 20627 dusartChunk5 = true := by decide
private lemma dusartChunk6_ok : checkPrimeChain 20627 27337 dusartChunk6 = true := by decide
private lemma dusartChunk7_ok : checkPrimeChain 27337 35221 dusartChunk7 = true := by decide
private lemma dusartChunk8_ok : checkPrimeChain 35221 44917 dusartChunk8 = true := by decide
private lemma dusartChunk9_ok : checkPrimeChain 44917 57427 dusartChunk9 = true := by decide
private lemma dusartChunk10_ok : checkPrimeChain 57427 73043 dusartChunk10 = true := by decide
private lemma dusartChunk11_ok : checkPrimeChain 73043 90289 dusartChunk11 = true := by decide
private lemma dusartChunk12_ok : checkPrimeChain 90289 111799 dusartChunk12 = true := by decide
private lemma dusartChunk13_ok : checkPrimeChain 111799 138469 dusartChunk13 = true := by decide
private lemma dusartChunk14_ok : checkPrimeChain 138469 171449 dusartChunk14 = true := by decide
private lemma dusartChunk15_ok : checkPrimeChain 171449 206827 dusartChunk15 = true := by decide
private lemma dusartChunk16_ok : checkPrimeChain 206827 249749 dusartChunk16 = true := by decide
private lemma dusartChunk17_ok : checkPrimeChain 249749 301349 dusartChunk17 = true := by decide
private lemma dusartChunk18_ok : checkPrimeChain 301349 363989 dusartChunk18 = true := by decide
private lemma dusartChunk19_ok : checkPrimeChain 363989 397763 dusartChunk19 = true := by decide

private lemma exists_prime_gap_mid {n : ℕ} (hlo : 3276 ≤ n) (hhi : n < 396738) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + n / bandDenom n := by
  by_cases h0 : n < 4621
  · exact exists_prime_in_chain dusartChunk0_ok hlo h0
  by_cases h1 : n < 6397
  · exact exists_prime_in_chain dusartChunk1_ok (by omega) h1
  by_cases h2 : n < 8627
  · exact exists_prime_in_chain dusartChunk2_ok (by omega) h2
  by_cases h3 : n < 11657
  · exact exists_prime_in_chain dusartChunk3_ok (by omega) h3
  by_cases h4 : n < 15679
  · exact exists_prime_in_chain dusartChunk4_ok (by omega) h4
  by_cases h5 : n < 20627
  · exact exists_prime_in_chain dusartChunk5_ok (by omega) h5
  by_cases h6 : n < 27337
  · exact exists_prime_in_chain dusartChunk6_ok (by omega) h6
  by_cases h7 : n < 35221
  · exact exists_prime_in_chain dusartChunk7_ok (by omega) h7
  by_cases h8 : n < 44917
  · exact exists_prime_in_chain dusartChunk8_ok (by omega) h8
  by_cases h9 : n < 57427
  · exact exists_prime_in_chain dusartChunk9_ok (by omega) h9
  by_cases h10 : n < 73043
  · exact exists_prime_in_chain dusartChunk10_ok (by omega) h10
  by_cases h11 : n < 90289
  · exact exists_prime_in_chain dusartChunk11_ok (by omega) h11
  by_cases h12 : n < 111799
  · exact exists_prime_in_chain dusartChunk12_ok (by omega) h12
  by_cases h13 : n < 138469
  · exact exists_prime_in_chain dusartChunk13_ok (by omega) h13
  by_cases h14 : n < 171449
  · exact exists_prime_in_chain dusartChunk14_ok (by omega) h14
  by_cases h15 : n < 206827
  · exact exists_prime_in_chain dusartChunk15_ok (by omega) h15
  by_cases h16 : n < 249749
  · exact exists_prime_in_chain dusartChunk16_ok (by omega) h16
  by_cases h17 : n < 301349
  · exact exists_prime_in_chain dusartChunk17_ok (by omega) h17
  by_cases h18 : n < 363989
  · exact exists_prime_in_chain dusartChunk18_ok (by omega) h18
  exact exists_prime_in_chain dusartChunk19_ok (by omega) (by omega)

private lemma real_log_le_band {n : ℕ} (hlo : 3276 ≤ n) (hhi : n < 396738) :
    2 * (Real.log (n : ℝ)) ^ 2 ≤ (bandDenom n : ℝ) := by
  have log_ub_of_pow (k : ℕ) (M : ℝ) (hnM : (n : ℝ) ≤ M) (hpos : (0 : ℝ) < (n : ℝ)) :
      Real.log (n : ℝ) ≤ (k : ℝ) * (6931471808 / 10000000000 : ℝ) + M / (2 : ℝ) ^ k - 1 := by
    have hdiv_pos : (0 : ℝ) < (n : ℝ) / (2 : ℝ) ^ k := by positivity
    have hlog_div := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hpos.ne' (by positivity), Real.log_pow] at hlog_div
    have hlog2 : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by
      have := Real.log_two_lt_d9; linarith
    have hM : (n : ℝ) / (2 : ℝ) ^ k ≤ M / (2 : ℝ) ^ k := by gcongr
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkl : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6931471808 / 10000000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 hk0
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have finish (d : ℕ) (B : ℝ) (hB : Real.log (n : ℝ) ≤ B) (hsq : 2 * B ^ 2 ≤ (d : ℝ)) :
      2 * (Real.log (n : ℝ)) ^ 2 ≤ (d : ℝ) := by
    have := pow_le_pow_left₀ hlog_nn hB 2; linarith
  simp only [bandDenom]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact finish 141 _ (log_ub_of_pow 12 4400 (by exact_mod_cast h1.le) hn_pos) (by norm_num)
  · exact finish 158 _ (log_ub_of_pow 13 7000 (by exact_mod_cast h2.le) hn_pos) (by norm_num)
  · exact finish 183 _ (log_ub_of_pow 14 14000 (by exact_mod_cast h3.le) hn_pos) (by norm_num)
  · exact finish 213 _ (log_ub_of_pow 15 30000 (by exact_mod_cast h4.le) hn_pos) (by norm_num)
  · exact finish 250 _ (log_ub_of_pow 16 70000 (by exact_mod_cast h5.le) hn_pos) (by norm_num)
  · exact finish 292 _ (log_ub_of_pow 17 170000 (by exact_mod_cast h6.le) hn_pos) (by norm_num)
  · exact finish 335 _
      (log_ub_of_pow 19 396737 (by exact_mod_cast (by omega : n ≤ 396737)) hn_pos) (by norm_num)

/-- **Proposition** (`results.tex:392-398`, `prop:dusar`, Dusart short-interval prime bound):
for every integer `n > 3275`, there exists a prime `p` with
`n < p ≤ n * (1 + 1 / (2 * (Real.log n) ^ 2))`. -/
theorem dusart_exists_prime_gt_of_gt_3275 {n : ℕ} (hn : 3275 < n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧
      (p : ℝ) ≤ (n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) := by
  by_cases hhi : n < 396738
  · obtain ⟨p, hp, hnp, hple⟩ := exists_prime_gap_mid hn hhi
    refine ⟨p, hp, hnp, ?_⟩
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hd_pos : 0 < bandDenom n := bandDenom_pos n
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hband := real_log_le_band hn hhi
    have hdiv_le : ((n / bandDenom n : ℕ) : ℝ) ≤ (n : ℝ) / (bandDenom n : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
      exact_mod_cast Nat.div_mul_le_self n (bandDenom n)
    have hinv : 1 / (bandDenom n : ℝ) ≤ 1 / (2 * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hband
    have hp_real : (p : ℝ) ≤ (n : ℝ) + ((n / bandDenom n : ℕ) : ℝ) := by exact_mod_cast hple
    calc (p : ℝ) ≤ (n : ℝ) + (n : ℝ) / (bandDenom n : ℝ) := by linarith
      _ = (n : ℝ) * (1 + 1 / (bandDenom n : ℝ)) := by ring
      _ ≤ (n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) := by gcongr
  · have hn_ge : (396738 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_not_lt hhi
    obtain ⟨p, hp, hnp, hp_le⟩ := PaperLib.Nat.dusart_exists_prime_Ioc hn_ge
    have hnp_nat : n < p := by exact_mod_cast hnp
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h2_le_25 : 2 * (Real.log (n : ℝ)) ^ 2 ≤ 25 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hinv : 1 / (25 * (Real.log (n : ℝ)) ^ 2) ≤ 1 / (2 * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) h2_le_25
    have hmul : (n : ℝ) * (1 + 1 / (25 * (Real.log (n : ℝ)) ^ 2)) ≤
        (n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    exact ⟨p, hp, hnp_nat, hp_le.trans hmul⟩

/-- Iterating `prop:dusar` `c + 1` times (`results.tex:399-403`): for every `n > 3275`, there
are at least `c + 1` primes in `(n, ⌊n * (1 + 1 / (2 * (Real.log n) ^ 2)) ^ (c + 1)⌋₊]`. -/
theorem card_primes_Ioc_ge_of_dusart (c : ℕ) {n : ℕ} (hn : 3275 < n) :
    c + 1 ≤
      ((Finset.Ioc n ⌊(n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) ^ (c + 1)⌋₊).filter
        Nat.Prime).card := by
  let f : ℕ → ℝ := fun x ↦ 1 + 1 / (2 * (Real.log (x : ℝ)) ^ 2)
  have hf_mono : ∀ ⦃a b : ℕ⦄, 3275 < a → a ≤ b → f b ≤ f a := by
    intro a b ha hab
    have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
    have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha1
    have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr hab)
    have hsq : 2 * (Real.log (a : ℝ)) ^ 2 ≤ 2 * (Real.log (b : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlog_pos.le hlog_le 2; linarith
    have hinv : 1 / (2 * (Real.log (b : ℝ)) ^ 2) ≤ 1 / (2 * (Real.log (a : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
    simp only [f]; linarith
  have hchain : ∀ m : ℕ, ∃ S : Finset ℕ,
      S.card = m ∧ ∀ p ∈ S, p.Prime ∧ n < p ∧ (p : ℝ) ≤ (n : ℝ) * (f n) ^ m := by
    intro m
    induction m with
    | zero => exact ⟨∅, rfl, fun _ hp ↦ False.elim (Finset.notMem_empty _ hp)⟩
    | succ m ih =>
      obtain ⟨S, hcard, hS⟩ := ih
      let M := if hne : S.Nonempty then S.max' hne else n
      have hM_ge : n ≤ M := by
        by_cases hne : S.Nonempty
        · simp only [M, hne, ↓reduceDIte]
          exact le_of_lt (hS (S.max' hne) (S.max'_mem hne)).2.1
        · simp only [M, hne, ↓reduceDIte, le_rfl]
      have hM_le : (M : ℝ) ≤ (n : ℝ) * (f n) ^ m := by
        by_cases hne : S.Nonempty
        · simp only [M, hne, ↓reduceDIte]
          exact (hS (S.max' hne) (S.max'_mem hne)).2.2
        · simp only [M, hne, ↓reduceDIte]
          have hfn_ge1 : 1 ≤ f n := by
            simp only [f]
            have h0 : 0 ≤ 1 / (2 * (Real.log (n : ℝ)) ^ 2) := by positivity
            linarith
          have hpow1 : 1 ≤ (f n) ^ m := one_le_pow₀ hfn_ge1
          calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) * (f n) ^ m := mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg n)
      obtain ⟨q, hq_prime, hMq, hq_ub⟩ :=
        dusart_exists_prime_gt_of_gt_3275 (lt_of_lt_of_le hn hM_ge)
      have hq_not_S : q ∉ S := fun hqS ↦ by
        have hne : S.Nonempty := ⟨q, hqS⟩
        have hle := S.le_max' q hqS
        have hM_eq : M = S.max' hne := by simp only [M, hne, ↓reduceDIte]
        omega
      refine ⟨insert q S, Finset.card_insert_of_notMem hq_not_S ▸ congrArg Nat.succ hcard, ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · refine ⟨hq_prime, lt_of_le_of_lt hM_ge hMq, ?_⟩
        have hfM : f M ≤ f n := hf_mono hn hM_ge
        have hfm_nn : 0 ≤ f M := by
          simp only [f]; have : 0 ≤ (Real.log (M : ℝ)) ^ 2 := sq_nonneg _; positivity
        have hfn_nn : 0 ≤ f n := by
          simp only [f]; have : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _; positivity
        calc (p : ℝ) ≤ (M : ℝ) * f M := hq_ub
          _ ≤ ((n : ℝ) * (f n) ^ m) * f M := mul_le_mul_of_nonneg_right hM_le hfm_nn
          _ ≤ ((n : ℝ) * (f n) ^ m) * f n := mul_le_mul_of_nonneg_left hfM (by positivity)
          _ = (n : ℝ) * (f n) ^ (m + 1) := by rw [pow_succ]; ring
      · obtain ⟨hp_p, hnp, hp_ub⟩ := hS p hpS
        have hf1 : 1 ≤ f n := by
          simp only [f]
          have h0 : 0 ≤ 1 / (2 * (Real.log (n : ℝ)) ^ 2) := by positivity
          linarith
        have hfn_nn : 0 ≤ f n := by linarith
        have hpow_le : (f n) ^ m ≤ (f n) ^ (m + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hfn_nn m) hf1
        exact ⟨hp_p, hnp, hp_ub.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg n))⟩
  obtain ⟨S, hcard, hS⟩ := hchain (c + 1)
  have hsub : S ⊆
      (Finset.Ioc n ⌊(n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) ^ (c + 1)⌋₊).filter
        Nat.Prime := by
    intro p hp
    obtain ⟨hp_p, hnp, hp_ub⟩ := hS p hp
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hnp, Nat.le_floor hp_ub⟩, hp_p⟩
  calc c + 1 = S.card := hcard.symm
    _ ≤ ((Finset.Ioc n
          ⌊(n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) ^ (c + 1)⌋₊).filter
        Nat.Prime).card := Finset.card_le_card hsub

/-- Faithful formalization of the paper's proof of **Theorem 4** (`results.tex:305-413`) using
`prop:dusar` (`dusart_exists_prime_gt_of_gt_3275`), `card_primes_Ioc_ge_of_dusart`, and
`Claim 1.4` (`real_claim_one_four`). (Uses Dusart's published pillar `Nat.dusart_exists_prime_Icc`
via `ShortIntervalGaps`; see `Arithmetic.finite_admitsPerfectPacking_of_gamma_eq` for the pure
standard-axioms proof.) -/
theorem finite_admitsPerfectPacking_of_gamma_eq_via_dusart (c : ℕ) :
    {n : ℕ | 0 < n ∧ gamma n n = c ∧ AdmitsPerfectPacking n n}.Finite := by
  have hlog_inv : Tendsto (fun n : ℕ ↦ 1 / (2 * (Real.log (n : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog
    have htop : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) hpow
    have hinv := tendsto_inv_atTop_zero.comp htop
    simpa only [Function.comp_def, one_div] using hinv
  have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hlog_inv
  have hpow : Tendsto
      (fun n : ℕ ↦ (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) ^ (c + 1)) atTop (𝓝 1) := by
    simpa using hbase.pow (c + 1)
  have hev_le := (tendsto_order.mp hpow).2 (7 / 5 : ℝ) (by norm_num)
  have hev := (eventually_gt_atTop 3275).and hev_le
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine (Finset.finite_toSet (Finset.range N)).subset fun n ⟨_, hgam, hadm⟩ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  have hnN : N ≤ n := Nat.not_lt.mp hlt
  obtain ⟨hn_gt, hle_75⟩ := hN n hnN
  have hcard_du := card_primes_Ioc_ge_of_dusart c hn_gt
  have hK_real := real_claim_one_four (by omega : 100 ≤ n)
  have hub_real :
      (n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) ^ (c + 1) ≤ (K n n : ℝ) := by
    have hmul : (n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) ^ (c + 1) ≤
        (n : ℝ) * (7 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hle_75.le (Nat.cast_nonneg n)
    linarith
  have hub_floor :
      ⌊(n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) ^ (c + 1)⌋₊ ≤ K n n :=
    Nat.floor_le_of_le (by exact_mod_cast hub_real)
  have hsub :
      (Finset.Ioc n ⌊(n : ℝ) * (1 + 1 / (2 * (Real.log (n : ℝ)) ^ 2)) ^ (c + 1)⌋₊).filter
        Nat.Prime ⊆ primeGapSet n n := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [mem_primeGapSet_iff]
    exact ⟨hp.1.1, hp.1.2.trans hub_floor, hp.2⟩
  have hgap : c < (primeGapSet n n).card :=
    lt_of_lt_of_le (Nat.lt_succ_self c) (hcard_du.trans (Finset.card_le_card hsub))
  exact not_admitsPerfectPacking_of_small_gap le_rfl (hgam ▸ hgap) hadm

end Papers.arxiv_2403_12195

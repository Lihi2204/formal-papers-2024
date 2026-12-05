module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.GeneratingSeries

/-!
# Linear Shuffle Relations for Finite Euler Sums and Finite Alternating MTVs

This module formalizes Theorems 3.1 and 3.2 (`main.tex` lines 443--542) of Jianqiang Zhao,
*Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple $T$-Values*
(`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

1. **Theorem 3.1 (`thm:FESshuffle`)**:
   linear shuffle relations `finiteEulerSum_shuffle_eq_tauRev`, `finiteEulerSum_shuffle_concat`,
   and `finiteEulerSum_shuffle_shift` for finite Euler sums $\zeta_{\mathcal{A}}$.
2. **Theorem 3.2 (`thm:FMTVshuffle`)**:
   linear shuffle relations `finiteAltMultipleT_shuffle_eq_tauRev`,
   `finiteAltMultipleT_shuffle_concat`, and `finiteAltMultipleT_shuffle_shift` for finite
   alternating multiple $T$-values $T_{\mathcal{A}}$.

(Theorem 3.4, Conjecture 3.5, and Propositions 3.6 and 3.16 are formalized in
`Papers.«arxiv-2403.18075».FMTVSumFormula`.)

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

/-! ### Section 3: Linear Shuffle Theorems for Finite Euler Sums & FMTVs (Theorems 3.1 & 3.2) -/

section LinearShuffleTheorems

private lemma isPIntegral_add {p : ℕ} {a b : ℚ} (ha : a.den.Coprime p) (hb : b.den.Coprime p) :
    (a + b).den.Coprime p := (ha.mul_left hb).coprime_dvd_left (Rat.add_den_dvd a b)

private lemma isPIntegral_mul {p : ℕ} {a b : ℚ} (ha : a.den.Coprime p) (hb : b.den.Coprime p) :
    (a * b).den.Coprime p := (ha.mul_left hb).coprime_dvd_left (Rat.mul_den_dvd a b)

private lemma isPIntegral_sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} {p : ℕ}
    (hf : ∀ x ∈ s, (f x).den.Coprime p) : (∑ x ∈ s, f x).den.Coprime p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact isPIntegral_add (hf x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma isPIntegral_prod {ι : Type*} {s : Finset ι} {f : ι → ℚ} {p : ℕ}
    (hf : ∀ x ∈ s, (f x).den.Coprime p) : (∏ x ∈ s, f x).den.Coprime p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact isPIntegral_mul (hf x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma isPIntegral_neg_one_pow (p k : ℕ) : ((-1 : ℚ) ^ k).den.Coprime p := by
  have h : ((-1 : ℚ) ^ k) = (((-1 : ℤ) ^ k : ℤ) : ℚ) := by push_cast; rfl
  rw [h, Rat.den_intCast]; exact Nat.coprime_one_left p

private noncomputable abbrev wordAlgFinsupp (f : WordAlg3) : Word3 →₀ ℚ :=
  MonoidAlgebra.coeffAddEquiv f

private lemma coeffAddEquiv_single (w : Word3) (c : ℚ) :
    MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single w c) = Finsupp.single w c := rfl

private def signedBlockLetters : SignedIndex → List Letter3
  | .pos a => List.replicate (a.1 - 1) .zero ++ [.pos]
  | .neg a => List.replicate (a.1 - 1) .zero ++ [.neg]

private lemma blockWordOfSigned_toList (x : SignedIndex) :
    (blockWordOfSigned x).toList = signedBlockLetters x := by cases x <;> rfl

private def signedIdxSign : SignedIndex → ℤ | .pos _ => 1 | .neg _ => -1
private def signedIdxAbs : SignedIndex → ℕ+ | .pos a => a | .neg a => a
private def mkSignedIdx (σ : ℤ) (a : ℕ+) : SignedIndex := if σ = -1 then .neg a else .pos a

private lemma ratCast_zmod_eq_zero_of_one_div_mul_eq {p : ℕ} (hp : p.Prime)
    {a b : ℚ} (hab : (1 / (p : ℚ)) * a = b) (hb : b.den.Coprime p) :
    have : Fact p.Prime := ⟨hp⟩
    (a : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : a = (p : ℚ) * b := by
    have h1 : (p : ℚ) * ((1 / (p : ℚ)) * a) = (p : ℚ) * b := congrArg ((p : ℚ) * ·) hab
    rwa [← mul_assoc, one_div, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_mul] at h1
  have haZ : a.num * (b.den : ℤ) = (p : ℤ) * b.num * (a.den : ℤ) := by
    have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have h1 : ((a.num : ℚ) / a.den) * (b.den : ℚ) = (p : ℚ) * (b.num : ℚ) := by
      calc ((a.num : ℚ) / a.den) * (b.den : ℚ)
          = a * (b.den : ℚ) := by rw [Rat.num_div_den]
        _ = ((p : ℚ) * b) * (b.den : ℚ) := by rw [ha]
        _ = (p : ℚ) * (b * (b.den : ℚ)) := by ring
        _ = (p : ℚ) * (((b.num : ℚ) / b.den) * (b.den : ℚ)) := by rw [Rat.num_div_den]
        _ = (p : ℚ) * (b.num : ℚ) := by rw [div_mul_cancel₀ _ hb0]
    have h2 : (a.num : ℚ) * (b.den : ℚ) = (p : ℚ) * (b.num : ℚ) * (a.den : ℚ) := by
      calc (a.num : ℚ) * (b.den : ℚ)
          = ((a.num : ℚ) / a.den) * (a.den : ℚ) * (b.den : ℚ) := by rw [div_mul_cancel₀ _ ha0]
        _ = (((a.num : ℚ) / a.den) * (b.den : ℚ)) * (a.den : ℚ) := by ring
        _ = (p : ℚ) * (b.num : ℚ) * (a.den : ℚ) := by rw [h1]
    exact_mod_cast h2
  have haden_dvd : a.den ∣ b.den := by
    have hdvd1 : a.den ∣ a.num.natAbs * b.den := ⟨p * b.num.natAbs, by
      have hnat := congrArg Int.natAbs haZ
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat; linarith⟩
    exact a.reduced.symm.dvd_of_dvd_mul_left hdvd1
  have hbden_ne : (b.den : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hp.coprime_iff_not_dvd.mp hb.symm
  have hz : (a.num : ZMod p) * (b.den : ZMod p) = 0 := by
    have hz' := congrArg (Int.cast : ℤ → ZMod p) haZ
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at hz'; exact hz'
  have hanum0 : (a.num : ZMod p) = 0 := (mul_eq_zero.mp hz).resolve_right hbden_ne
  dsimp only
  rw [Rat.cast_def, hanum0, zero_div]

private lemma ratCast_zmod_add_of_isPIntegral {p : ℕ} (hp : p.Prime)
    {a b : ℚ} (ha : a.den.Coprime p) (hb : b.den.Coprime p) :
    have : Fact p.Prime := ⟨hp⟩
    ((a + b : ℚ) : ZMod p) = (a : ZMod p) + (b : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩; dsimp only
  have haden : ((a.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hp.coprime_iff_not_dvd.mp ha.symm
  have hbden : ((b.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hp.coprime_iff_not_dvd.mp hb.symm
  have habden : (((a + b).den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hp.coprime_iff_not_dvd.mp (isPIntegral_add ha hb).symm
  have hrat : ((a + b).num : ℚ) * (a.den : ℚ) * (b.den : ℚ) =
      ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by
    calc ((a + b).num : ℚ) * (a.den : ℚ) * (b.den : ℚ)
        = (((a + b).num : ℚ) / (a + b).den) * ((a + b).den : ℚ) * (a.den : ℚ) * (b.den : ℚ) := by
          rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (a + b).den_nz)]
      _ = (a + b) * (a.den : ℚ) * (b.den : ℚ) * ((a + b).den : ℚ) := by
          rw [Rat.num_div_den]; ring
      _ = (a * (a.den : ℚ) * (b.den : ℚ) + b * (b.den : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by
          ring
      _ = ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by
          have ha_nd : a * (a.den : ℚ) = (a.num : ℚ) := by
            conv_lhs => arg 1; rw [← Rat.num_div_den a]
            exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr a.den_nz)
          have hb_nd : b * (b.den : ℚ) = (b.num : ℚ) := by
            conv_lhs => arg 1; rw [← Rat.num_div_den b]
            exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr b.den_nz)
          rw [ha_nd, hb_nd]
  have hint : ((a + b).num : ℤ) * (a.den : ℤ) * (b.den : ℤ) =
      ((a.num : ℤ) * (b.den : ℤ) + (b.num : ℤ) * (a.den : ℤ)) * ((a + b).den : ℤ) := by
    exact_mod_cast hrat
  have hz := congrArg (Int.cast : ℤ → ZMod p) hint
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hz
  rw [Rat.cast_def, Rat.cast_def, Rat.cast_def]
  field_simp [habden, haden, hbden]
  linear_combination hz

private lemma ratCast_zmod_sum_of_isPIntegral {ι : Type*} (s : Finset ι) {p : ℕ} (hp : p.Prime)
    (f : ι → ℚ) (hf : ∀ i ∈ s, (f i).den.Coprime p) :
    have : Fact p.Prime := ⟨hp⟩
    ((∑ i ∈ s, f i : ℚ) : ZMod p) = ∑ i ∈ s, (f i : ZMod p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      ratCast_zmod_add_of_isPIntegral hp (hf x (Finset.mem_insert_self x s))
        (isPIntegral_sum fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)),
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

private lemma ratCast_zmod_mul_of_isPIntegral {p : ℕ} (hp : p.Prime)
    {a b : ℚ} (ha : a.den.Coprime p) (hb : b.den.Coprime p) :
    have : Fact p.Prime := ⟨hp⟩
    ((a * b : ℚ) : ZMod p) = (a : ZMod p) * (b : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩; dsimp only
  have haden : ((a.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hp.coprime_iff_not_dvd.mp ha.symm
  have hbden : ((b.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hp.coprime_iff_not_dvd.mp hb.symm
  have habden : (((a * b).den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hp.coprime_iff_not_dvd.mp (isPIntegral_mul ha hb).symm
  have hrat : ((a * b).num : ℚ) * (a.den : ℚ) * (b.den : ℚ) =
      ((a.num : ℚ) * (b.num : ℚ)) * ((a * b).den : ℚ) := by
    calc ((a * b).num : ℚ) * (a.den : ℚ) * (b.den : ℚ)
        = (((a * b).num : ℚ) / (a * b).den) * ((a * b).den : ℚ) * (a.den : ℚ) * (b.den : ℚ) := by
          rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (a * b).den_nz)]
      _ = (a * (a.den : ℚ)) * (b * (b.den : ℚ)) * ((a * b).den : ℚ) := by
          rw [Rat.num_div_den]; ring
      _ = ((a.num : ℚ) * (b.num : ℚ)) * ((a * b).den : ℚ) := by
          have ha_nd : a * (a.den : ℚ) = (a.num : ℚ) := by
            conv_lhs => arg 1; rw [← Rat.num_div_den a]
            exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr a.den_nz)
          have hb_nd : b * (b.den : ℚ) = (b.num : ℚ) := by
            conv_lhs => arg 1; rw [← Rat.num_div_den b]
            exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr b.den_nz)
          rw [ha_nd, hb_nd]
  have hint : ((a * b).num : ℤ) * (a.den : ℤ) * (b.den : ℤ) =
      ((a.num : ℤ) * (b.num : ℤ)) * ((a * b).den : ℤ) := by exact_mod_cast hrat
  have hz := congrArg (Int.cast : ℤ → ZMod p) hint
  simp only [Int.cast_mul, Int.cast_natCast] at hz
  rw [Rat.cast_def, Rat.cast_def, Rat.cast_def]
  field_simp [habden, haden, hbden]
  linear_combination hz

private lemma ratCast_zmod_prod_of_isPIntegral {ι : Type*} (s : Finset ι) {p : ℕ} (hp : p.Prime)
    (f : ι → ℚ) (hf : ∀ i ∈ s, (f i).den.Coprime p) :
    have : Fact p.Prime := ⟨hp⟩
    ((∏ i ∈ s, f i : ℚ) : ZMod p) = ∏ i ∈ s, (f i : ZMod p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      ratCast_zmod_mul_of_isPIntegral hp (hf x (Finset.mem_insert_self x s))
        (isPIntegral_prod fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)),
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

private lemma isPIntegral_descFactor {p : ℕ} (hp : p.Prime) (x : SignedIndex)
    (e m : ℕ) (hm0 : 0 < m) (hmp : m < p) :
    ((signedIndexRingSign ℚ x ^ e) / ((m : ℚ) ^ x.abs)).den.Coprime p := by
  have h1 : (signedIndexRingSign ℚ x ^ e).den.Coprime p := by
    cases x <;> simp [signedIndexRingSign_def]
  have h2 : (((m : ℚ) ^ x.abs)⁻¹).den.Coprime p := by
    set q : ℚ := ((m : ℚ) ^ x.abs)⁻¹
    have hq_eq : Rat.divInt 1 (m ^ x.abs) = q := by
      rw [Rat.divInt_eq_div]; dsimp [q]; push_cast; rw [one_div]
    have hdvd : q.den ∣ m ^ x.abs := Int.ofNat_dvd.mp (hq_eq ▸ Rat.den_dvd 1 (m ^ x.abs))
    have hcop : (m ^ x.abs).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr
        (fun h ↦ Nat.not_dvd_of_pos_of_lt hm0 hmp (hp.dvd_of_dvd_pow h))).symm
    exact Nat.Coprime.coprime_dvd_left hdvd hcop
  rw [div_eq_mul_inv]
  exact isPIntegral_mul h1 h2

private lemma ratCast_descFactor {p : ℕ} (hp : p.Prime) (x : SignedIndex)
    (e m : ℕ) (hm0 : 0 < m) (hmp : m < p) :
    have : Fact p.Prime := ⟨hp⟩
    (((signedIndexRingSign ℚ x ^ e) / ((m : ℚ) ^ x.abs) : ℚ) : ZMod p) =
      (signedIndexRingSign (ZMod p) x ^ e) / ((m : ZMod p) ^ x.abs) := by
  have : Fact p.Prime := ⟨hp⟩; dsimp only
  have hm_ne : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hm0 hmp
  have hpow_ne : ((m : ZMod p) ^ x.abs) ≠ 0 := pow_ne_zero _ hm_ne
  have hsgn : ((signedIndexRingSign ℚ x ^ e : ℚ) : ZMod p) =
      signedIndexRingSign (ZMod p) x ^ e := by
    cases x <;> simp [signedIndexRingSign_def, Rat.cast_pow]
  have hmul : (((signedIndexRingSign ℚ x ^ e) / ((m : ℚ) ^ x.abs) : ℚ) : ZMod p) *
      ((m : ZMod p) ^ x.abs) = signedIndexRingSign (ZMod p) x ^ e := by
    have hden_int : (((m : ℚ) ^ x.abs : ℚ)).den.Coprime p := by
      have hcast : ((m : ℚ) ^ x.abs : ℚ) = (((m ^ x.abs : ℕ) : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast, Rat.den_intCast]; exact Nat.coprime_one_left p
    have hmul_q : ((signedIndexRingSign ℚ x ^ e) / ((m : ℚ) ^ x.abs)) * ((m : ℚ) ^ x.abs) =
        signedIndexRingSign ℚ x ^ e :=
      div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    have hcast_mul := ratCast_zmod_mul_of_isPIntegral hp
      (isPIntegral_descFactor hp x e m hm0 hmp) hden_int
    dsimp only at hcast_mul
    have hden_cast : (((m : ℚ) ^ x.abs : ℚ) : ZMod p) = (m : ZMod p) ^ x.abs := by
      rw [Rat.cast_pow, Rat.cast_natCast]
    rw [hmul_q, hsgn, hden_cast] at hcast_mul
    exact hcast_mul.symm
  exact eq_div_of_mul_eq hpow_ne hmul

private lemma isPIntegral_descTruncatedEulerSum {p : ℕ} (hp : p.Prime) (s : List SignedIndex) :
    (descTruncatedEulerSum ℚ p s).den.Coprime p := by
  rw [descTruncatedEulerSum_def]
  refine isPIntegral_sum fun n _ ↦ isPIntegral_prod fun j _ ↦ ?_
  exact isPIntegral_descFactor hp s[j] (n.1 j) (n.1 j) (n.2.2 j).1 (n.2.2 j).2

private lemma ratCast_descTruncatedEulerSum {p : ℕ} (hp : p.Prime) (s : List SignedIndex) :
    have : Fact p.Prime := ⟨hp⟩
    (descTruncatedEulerSum ℚ p s : ZMod p) = descTruncatedEulerSum (ZMod p) p s := by
  have : Fact p.Prime := ⟨hp⟩; dsimp only
  rw [descTruncatedEulerSum_def, descTruncatedEulerSum_def,
    ratCast_zmod_sum_of_isPIntegral _ hp _ (fun n _ ↦ isPIntegral_prod fun j _ ↦
      isPIntegral_descFactor hp s[j] (n.1 j) (n.1 j) (n.2.2 j).1 (n.2.2 j).2)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ratCast_zmod_prod_of_isPIntegral _ hp _ (fun j _ ↦
    isPIntegral_descFactor hp s[j] (n.1 j) (n.1 j) (n.2.2 j).1 (n.2.2 j).2)]
  refine Finset.prod_congr rfl fun j _ ↦
    ratCast_descFactor hp s[j] (n.1 j) (n.1 j) (n.2.2 j).1 (n.2.2 j).2

private lemma isPIntegral_descTruncatedAltT {p : ℕ} (hp : p.Prime) (s : List SignedIndex) :
    (descTruncatedAltT ℚ p s).den.Coprime p := by
  rw [descTruncatedAltT_def]
  refine isPIntegral_sum fun n _ ↦ isPIntegral_prod fun j _ ↦ ?_
  exact isPIntegral_descFactor hp s[j] ((n.1 j - (s.length - j.1)) / 2) (n.1 j)
    (n.2.2 j).1 (n.2.2 j).2

private lemma ratCast_descTruncatedAltT {p : ℕ} (hp : p.Prime) (s : List SignedIndex) :
    have : Fact p.Prime := ⟨hp⟩
    (descTruncatedAltT ℚ p s : ZMod p) = descTruncatedAltT (ZMod p) p s := by
  have : Fact p.Prime := ⟨hp⟩; dsimp only
  rw [descTruncatedAltT_def, descTruncatedAltT_def,
    ratCast_zmod_sum_of_isPIntegral _ hp _ (fun n _ ↦ isPIntegral_prod fun j _ ↦
      isPIntegral_descFactor hp s[j] ((n.1 j - (s.length - j.1)) / 2) (n.1 j)
        (n.2.2 j).1 (n.2.2 j).2)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ratCast_zmod_prod_of_isPIntegral _ hp _ (fun j _ ↦
    isPIntegral_descFactor hp s[j] ((n.1 j - (s.length - j.1)) / 2) (n.1 j)
      (n.2.2 j).1 (n.2.2 j).2)]
  refine Finset.prod_congr rfl fun j _ ↦
    ratCast_descFactor hp s[j] ((n.1 j - (s.length - j.1)) / 2) (n.1 j)
      (n.2.2 j).1 (n.2.2 j).2

private lemma wordDepth_zero_pow_pos_mul (k : ℕ) (w : Word3) :
    wordDepth (FreeMonoid.of .zero ^ k * (FreeMonoid.of .pos * w)) = wordDepth w + 1 := by
  rw [wordDepth_mul, wordDepth_zero_pow, zero_add, wordDepth_of_mul]; simp; omega

private lemma zero_pow_pos_mul_ne_one (k : ℕ) (w : Word3) :
    FreeMonoid.of .zero ^ k * (FreeMonoid.of .pos * w) ≠ 1 := by
  intro h; have := congrArg wordDepth h
  rw [wordDepth_zero_pow_pos_mul] at this; simp [wordDepth_one] at this

private lemma isAdmissibleTailWord_zero_pow_pos_mul (k : ℕ) {w : Word3}
    (hw : IsAdmissibleTailWord w) :
    IsAdmissibleTailWord (FreeMonoid.of .zero ^ k * (FreeMonoid.of .pos * w)) := by
  induction k with
  | zero => simpa using isAdmissibleTailWord_of_pos_mul hw
  | succ k ih =>
    right; rw [pow_succ', mul_assoc, FreeMonoid.toList_of_mul]
    rcases ih with h1 | ⟨hlast, hne⟩
    · exact absurd h1 (zero_pow_pos_mul_ne_one k w)
    · exact ⟨by rwa [List.getLast?_cons_of_ne_nil hne], List.cons_ne_nil _ _⟩

private noncomputable def wordAlgLin {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (x : WordAlg3) : M :=
  (wordAlgFinsupp x).sum fun w c ↦ c • f w

private lemma wordAlgLin_eq_sum {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (x : WordAlg3) :
    wordAlgLin f x = ∑ w ∈ (wordAlgFinsupp x).support, wordAlgFinsupp x w • f w := rfl

private lemma wordAlgLin_single {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (w : Word3) (c : ℚ) :
    wordAlgLin f (MonoidAlgebra.single w c) = c • f w := by
  unfold wordAlgLin
  simp only [coeffAddEquiv_single]
  exact Finsupp.sum_single_index (zero_smul _ _)

private lemma wordAlgLin_zero {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) : wordAlgLin f 0 = 0 := by
  unfold wordAlgLin; simp

private lemma wordAlgLin_add {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (x y : WordAlg3) :
    wordAlgLin f (x + y) = wordAlgLin f x + wordAlgLin f y := by
  unfold wordAlgLin
  simp only [map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma wordAlgLin_smul {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (c : ℚ) (x : WordAlg3) :
    wordAlgLin f (c • x) = c • wordAlgLin f x := by
  classical
  unfold wordAlgLin
  change ∑ w ∈ (c • MonoidAlgebra.coeffAddEquiv x).support,
      ((c • MonoidAlgebra.coeffAddEquiv x) w) • f w =
    c • ∑ w ∈ (MonoidAlgebra.coeffAddEquiv x).support,
      (MonoidAlgebra.coeffAddEquiv x w) • f w
  rw [Finset.smul_sum]
  refine (Finset.sum_subset Finsupp.support_smul fun w _ hw ↦ ?_).trans
    (Finset.sum_congr rfl fun w _ ↦ ?_)
  · have hw0 : (c • MonoidAlgebra.coeffAddEquiv x) w = 0 := Finsupp.notMem_support_iff.mp hw
    rw [hw0, zero_smul]
  · simp [mul_smul]

private lemma wordAlgLin_finset_sum {ι : Type*} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (s : Finset ι) (g : ι → WordAlg3) :
    wordAlgLin f (∑ i ∈ s, g i) = ∑ i ∈ s, wordAlgLin f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wordAlgLin_zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, wordAlgLin_add, ih]

private lemma wordAlgLin_list_sum {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (L : List WordAlg3) :
    wordAlgLin f L.sum = (L.map (wordAlgLin f)).sum := by
  induction L with | nil => exact wordAlgLin_zero f | cons a as ih => simp [wordAlgLin_add, ih]

private lemma finiteEulerSumLin_eq_wordAlgLin (f : WordAlg3) :
    finiteEulerSumLin f = wordAlgLin finiteEulerSumWord f := by
  rw [finiteEulerSumLin_def]; rfl

private lemma finiteAltMultipleTLin_eq_wordAlgLin (f : WordAlg3) :
    finiteAltMultipleTLin f = wordAlgLin finiteAltMultipleTWord f := by
  rw [finiteAltMultipleTLin_def]; rfl

private lemma coeff_p_eulerPowerSeriesLin_pos_mul (f : WordAlg3)
    (hf : ∀ w ∈ (wordAlgFinsupp f).support, IsAdmissibleTailWord w) {p : ℕ} (hp : p.Prime) :
    PowerSeries.coeff p
        (wordAlgLin eulerPowerSeries (MonoidAlgebra.single (FreeMonoid.of .pos) 1 * f)) =
      (1 / (p : ℚ)) *
        wordAlgLin (fun w ↦ descTruncatedEulerSum ℚ p (signedListOfWord (wordToSeries w))) f := by
  have hmul : MonoidAlgebra.single (FreeMonoid.of Letter3.pos) (1 : ℚ) * f =
      ∑ w ∈ (wordAlgFinsupp f).support,
        MonoidAlgebra.single (FreeMonoid.of .pos * w) (wordAlgFinsupp f w) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
    simp only [Finsupp.sum, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
    rfl
  rw [hmul, wordAlgLin_finset_sum, map_sum, wordAlgLin_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [wordAlgLin_single, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_p_eulerPowerSeries_pos_mul (hf w hw) hp,
    smul_eq_mul, ← mul_assoc, mul_comm (wordAlgFinsupp f w), mul_assoc]

private lemma coeff_p_altTPowerSeriesLin_pos_mul (f : WordAlg3)
    (hf : ∀ w ∈ (wordAlgFinsupp f).support, IsAdmissibleTailWord w ∧ Even (wordDepth w))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    PowerSeries.coeff p
        (wordAlgLin altTPowerSeries (MonoidAlgebra.single (FreeMonoid.of .pos) 1 * f)) =
      (1 / (p : ℚ)) *
        wordAlgLin (fun w ↦ descTruncatedAltT ℚ p (signedListOfWord (wordToSeries w))) f := by
  have hmul : MonoidAlgebra.single (FreeMonoid.of Letter3.pos) (1 : ℚ) * f =
      ∑ w ∈ (wordAlgFinsupp f).support,
        MonoidAlgebra.single (FreeMonoid.of .pos * w) (wordAlgFinsupp f w) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
    simp only [Finsupp.sum, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
    rfl
  rw [hmul, wordAlgLin_finset_sum, map_sum, wordAlgLin_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [wordAlgLin_single, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_p_altTPowerSeries_pos_mul (hf w hw).1 (hf w hw).2 hp hp2,
    smul_eq_mul, ← mul_assoc, mul_comm (wordAlgFinsupp f w), mul_assoc]

private lemma coeff_p_iter_mul_p_integral (isAltT : Bool) {u v : Word3}
    (hu : u ≠ 1) (hv : v ≠ 1) {p : ℕ} (hp : p.Prime) :
    (PowerSeries.coeff p
      ((if isAltT then altTPowerSeries u else eulerPowerSeries u) *
       (if isAltT then altTPowerSeries v else eulerPowerSeries v))).den.Coprime p := by
  rw [PowerSeries.coeff_mul]
  refine isPIntegral_sum fun x hx ↦ ?_
  have hxsum := Finset.mem_antidiagonal.mp hx
  by_cases hx1 : x.1 = 0
  · have h0 : PowerSeries.coeff x.1
        (if isAltT then altTPowerSeries u else eulerPowerSeries u) = 0 := by
      cases isAltT <;> simp [hx1, coeff_eulerPowerSeries_zero_of_ne_one hu,
        coeff_altTPowerSeries_zero_of_ne_one hu]
    simp [h0]
  · by_cases hx2 : x.2 = 0
    · have h0 : PowerSeries.coeff x.2
          (if isAltT then altTPowerSeries v else eulerPowerSeries v) = 0 := by
        cases isAltT <;> simp [hx2, coeff_eulerPowerSeries_zero_of_ne_one hv,
          coeff_altTPowerSeries_zero_of_ne_one hv]
      simp [h0]
    · cases isAltT
      · exact isPIntegral_mul (coeff_eulerPowerSeries_p_integral u hp (by omega))
          (coeff_eulerPowerSeries_p_integral v hp (by omega))
      · exact isPIntegral_mul (coeff_altTPowerSeries_p_integral u hp (by omega))
          (coeff_altTPowerSeries_p_integral v hp (by omega))

private lemma mem_wordShuffle3_of_mem_support {u v w : Word3}
    (hw : w ∈ (wordAlgFinsupp
      (algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1))).support) :
    w ∈ wordShuffle3 u v := by
  rw [Finsupp.mem_support_iff] at hw
  dsimp only [wordAlgFinsupp] at hw
  rw [algShuffle3_single, mul_one] at hw
  suffices h : ∀ (L : List Word3),
      (MonoidAlgebra.coeffAddEquiv (L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) w ≠ 0 →
      w ∈ L from h _ hw
  intro L
  induction L with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons, map_add, Finsupp.add_apply,
      coeffAddEquiv_single, Finsupp.single_apply]
    intro hne
    by_cases hwz : z = w
    · exact hwz ▸ List.mem_cons_self ..
    · split_ifs at hne
      rw [zero_add] at hne
      exact List.mem_cons_of_mem _ (ih hne)

private lemma mkKanekoZagier_finiteEulerSumLin (f : WordAlg3)
    (hf_int : ∀ (p : {p : ℕ // p.Prime}) (w : Word3),
      w ∈ (wordAlgFinsupp f).support → (wordAlgFinsupp f w).den.Coprime p.1) :
    finiteEulerSumLin f = mkKanekoZagier fun p ↦
      have : Fact p.1.Prime := ⟨p.2⟩
      ((wordAlgLin
          (fun w ↦ descTruncatedEulerSum ℚ p.1 (signedListOfWord (wordToSeries w))) f : ℚ) :
        ZMod p.1) := by
  rw [finiteEulerSumLin_eq_wordAlgLin]
  simp only [wordAlgLin, finiteEulerSumWord_def, Finsupp.sum, finiteEulerSum_def,
    rat_smul_mkKanekoZagier, ← map_sum]
  congr 1; funext p
  rw [Finset.sum_apply p (wordAlgFinsupp f).support
      (fun x (q : Nat.Primes) ↦
        have : Fact q.1.Prime := ⟨q.2⟩
        ((wordAlgFinsupp f x : ℚ) : ZMod q.1) *
          descTruncatedEulerSum (ZMod q.1) q.1 (signedListOfWord (wordToSeries x)))]
  rcases p with ⟨p, hp⟩; have : Fact p.Prime := ⟨hp⟩; dsimp only
  simp_rw [smul_eq_mul]
  rw [ratCast_zmod_sum_of_isPIntegral _ hp _ (fun w hw ↦ isPIntegral_mul
      (hf_int ⟨p, hp⟩ w hw)
      (isPIntegral_descTruncatedEulerSum hp (signedListOfWord (wordToSeries w))))]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [ratCast_zmod_mul_of_isPIntegral hp (hf_int ⟨p, hp⟩ w hw)
      (isPIntegral_descTruncatedEulerSum hp (signedListOfWord (wordToSeries w))),
    ratCast_descTruncatedEulerSum hp]

private lemma mkKanekoZagier_finiteAltMultipleTLin (f : WordAlg3)
    (hf_int : ∀ (p : {p : ℕ // p.Prime}) (w : Word3),
      w ∈ (wordAlgFinsupp f).support → (wordAlgFinsupp f w).den.Coprime p.1) :
    finiteAltMultipleTLin f = mkKanekoZagier fun p ↦
      have : Fact p.1.Prime := ⟨p.2⟩
      ((wordAlgLin (fun w ↦ descTruncatedAltT ℚ p.1 (signedListOfWord (wordToSeries w))) f : ℚ) :
        ZMod p.1) := by
  rw [finiteAltMultipleTLin_eq_wordAlgLin]
  simp only [wordAlgLin, finiteAltMultipleTWord_def, Finsupp.sum, finiteAltMultipleT_def,
    rat_smul_mkKanekoZagier, ← map_sum]
  congr 1; funext p
  rw [Finset.sum_apply p (wordAlgFinsupp f).support
      (fun x (q : Nat.Primes) ↦
        have : Fact q.1.Prime := ⟨q.2⟩
        ((wordAlgFinsupp f x : ℚ) : ZMod q.1) *
          descTruncatedAltT (ZMod q.1) q.1 (signedListOfWord (wordToSeries x)))]
  rcases p with ⟨p, hp⟩; have : Fact p.Prime := ⟨hp⟩; dsimp only
  simp_rw [smul_eq_mul]
  rw [ratCast_zmod_sum_of_isPIntegral _ hp _ (fun w hw ↦ isPIntegral_mul
      (hf_int ⟨p, hp⟩ w hw)
      (isPIntegral_descTruncatedAltT hp (signedListOfWord (wordToSeries w))))]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [ratCast_zmod_mul_of_isPIntegral hp (hf_int ⟨p, hp⟩ w hw)
      (isPIntegral_descTruncatedAltT hp (signedListOfWord (wordToSeries w))),
    ratCast_descTruncatedAltT hp]

private lemma isPIntegral_algShuffle3_single (u v w : Word3) (p : ℕ) :
    (wordAlgFinsupp
      (algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) w).den.Coprime p := by
  dsimp only [wordAlgFinsupp]
  rw [algShuffle3_single, mul_one]
  induction (wordShuffle3 u v) with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, map_add, Finsupp.add_apply,
      coeffAddEquiv_single, Finsupp.single_apply]
    refine isPIntegral_add ?_ ih
    split_ifs <;> simp

private lemma isUnsignedWord_to_posList {w : Word3} (hw : IsUnsignedWord w) :
    ∃ s : List ℕ+, w = wordOfSignedList (s.map SignedIndex.pos) := by
  refine ⟨(signedListOfWord w).map signedIdxAbs, ?_⟩
  conv_lhs => rw [← wordOfSignedList_signedListOfWord hw.1]
  congr 1
  have hpos : ∀ x ∈ signedListOfWord w, ∃ a : ℕ+, x = .pos a := by
    have hgen : ∀ (l : List Letter3) (k : ℕ), (∀ c ∈ l, c ≠ .neg) →
        ∀ x ∈ signedListOfLetterList l k, ∃ a : ℕ+, x = .pos a := by
      intro l; induction l with
      | nil => simp [signedListOfLetterList_def]
      | cons c rest ih =>
        intro k hc x hx
        cases c with
        | zero =>
          exact ih (k + 1) (fun d hd ↦ hc d (List.mem_cons_of_mem _ hd)) x hx
        | pos =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨_, rfl⟩
          · exact ih 0 (fun d hd ↦ hc d (List.mem_cons_of_mem _ hd)) x hx'
        | neg => exact absurd rfl (hc .neg (List.mem_cons_self ..))
    exact hgen w.toList 0 hw.2
  suffices h : ∀ l : List SignedIndex, (∀ x ∈ l, ∃ a : ℕ+, x = .pos a) →
      l.map (SignedIndex.pos ∘ signedIdxAbs) = l by
    rw [List.map_map]
    exact (h _ hpos).symm
  intro l hl
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := hl x (List.mem_cons.mpr (Or.inl rfl))
    subst ha
    simp [signedIdxAbs, ih (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))]

private lemma isUnsignedWord_wordOfSignedList_pos (s : List ℕ+) :
    IsUnsignedWord (wordOfSignedList (s.map SignedIndex.pos)) := by
  refine ⟨isAdmissibleTailWord_wordOfSignedList _, ?_⟩
  induction s with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, wordOfSignedList_cons, FreeMonoid.toList_mul, blockWordOfSigned_toList]
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_append.mp h1 with h0 | hpos
      · have := (List.mem_replicate.mp h0).2; simp [this]
      · simp at hpos; simp [hpos]
    · exact ih c h2

private lemma isUnsignedWord_mul {u v : Word3} (hu : IsUnsignedWord u) (hv : IsUnsignedWord v) :
    IsUnsignedWord (u * v) := by
  obtain ⟨su, rfl⟩ := isUnsignedWord_to_posList hu
  obtain ⟨sv, rfl⟩ := isUnsignedWord_to_posList hv
  rw [← wordOfSignedList_append, ← List.map_append]
  exact isUnsignedWord_wordOfSignedList_pos _

private lemma tauRev_single_pos_cons (a : ℕ+) (rest : List ℕ+) :
    tauRev (MonoidAlgebra.single (wordOfSignedList ((a :: rest).map SignedIndex.pos)) 1) =
      ((-1 : ℚ) ^ (a : ℕ)) •
        (tauRev (MonoidAlgebra.single (wordOfSignedList (rest.map SignedIndex.pos)) 1) *
          MonoidAlgebra.single (FreeMonoid.of .zero ^ ((a : ℕ) - 1) * FreeMonoid.of .pos) 1) := by
  simp only [tauRev_def, coeffAddEquiv_single, Finsupp.sum_single_index, zero_smul,
    one_smul, tauRevWord_def, signedListOfWord_wordOfSignedList]
  simp only [List.map_cons, List.reverse_cons, wordOfSignedList_append,
    wordOfSignedList_cons, wordOfSignedList_nil, mul_one, blockWordOfSigned_pos,
    SignedIndex.weight_cons, SignedIndex.pos_abs]
  rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single, smul_eq_mul, ← pow_add]
  rfl

/-- **Theorem 3.1(iii)** (`\ref{thm:FESshuffle}`, `main.tex` line 453):
$\zeta_{\mathcal{A}}((\mathtt{x}_0^{s-1}\mathtt{x}_1 \mathbf{u}) \shuffle \mathbf{v}) =
  (-1)^s \zeta_{\mathcal{A}}(\mathbf{u} \shuffle (\mathtt{x}_0^{s-1}\mathtt{x}_1 \mathbf{v}))$. -/
theorem finiteEulerSum_shuffle_shift (s : ℕ) (hs : 1 ≤ s) {u v : Word3}
    (hu : IsUnsignedWord u) (hv : IsAdmissibleTailWord v) :
    finiteEulerSumLin
        (algShuffle3
          (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1) * (FreeMonoid.of .pos * u)) 1)
          (MonoidAlgebra.single v 1)) =
      ((-1 : ℚ) ^ s) •
        finiteEulerSumLin
          (algShuffle3 (MonoidAlgebra.single u 1)
            (MonoidAlgebra.single
              (FreeMonoid.of .zero ^ (s - 1) * (FreeMonoid.of .pos * v)) 1)) := by
  set L := algShuffle3
    (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1) * (FreeMonoid.of .pos * u)) 1)
    (MonoidAlgebra.single v 1)
  set R := algShuffle3 (MonoidAlgebra.single u 1)
    (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1) * (FreeMonoid.of .pos * v)) 1)
  set F := L + (-1 : ℚ) • ((-1 : ℚ) ^ s) • R
  have hF_int : ∀ (p : {p : ℕ // p.Prime}) (w : Word3),
      w ∈ (wordAlgFinsupp F).support → (wordAlgFinsupp F w).den.Coprime p.1 := by
    intro p w _
    have hcoeff : wordAlgFinsupp F w =
        wordAlgFinsupp L w + (-1 : ℚ) * (((-1 : ℚ) ^ s) * wordAlgFinsupp R w) := by
      simp [F, map_add]
    rw [hcoeff]
    exact isPIntegral_add (isPIntegral_algShuffle3_single _ _ w p.1)
      (isPIntegral_mul (by norm_num)
        (isPIntegral_mul (isPIntegral_neg_one_pow p.1 s)
          (isPIntegral_algShuffle3_single _ _ w p.1)))
  have hlinF : wordAlgLin finiteEulerSumWord F =
      wordAlgLin finiteEulerSumWord L +
        (-1 : ℚ) • ((-1 : ℚ) ^ s) • wordAlgLin finiteEulerSumWord R := by
    change wordAlgLin finiteEulerSumWord (L + (-1 : ℚ) • ((-1 : ℚ) ^ s) • R) = _
    rw [wordAlgLin_add, wordAlgLin_smul, wordAlgLin_smul]
  simp only [finiteEulerSumLin_eq_wordAlgLin]
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℚ, ← hlinF,
    ← finiteEulerSumLin_eq_wordAlgLin, mkKanekoZagier_finiteEulerSumLin F hF_int]
  refine mkKanekoZagier_eq_zero_of_forall_odd_prime fun p _ ↦ ?_
  rcases p with ⟨p, hp⟩; have : Fact p.Prime := ⟨hp⟩; dsimp only
  have hsupp : ∀ w ∈ (wordAlgFinsupp F).support, IsAdmissibleTailWord w := by
    intro w hw
    have hw' : w ∈ (wordAlgFinsupp L + (-1 : ℚ) • ((-1 : ℚ) ^ s) • wordAlgFinsupp R).support := by
      simpa [F, map_add, map_smul] using hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw') with h1 | h2
    · exact isAdmissibleTailWord_of_mem_wordShuffle3
        (isAdmissibleTailWord_zero_pow_pos_mul _ hu.1) hv
        (mem_wordShuffle3_of_mem_support h1)
    · exact isAdmissibleTailWord_of_mem_wordShuffle3 hu.1
        (isAdmissibleTailWord_zero_pow_pos_mul _ hv)
        (mem_wordShuffle3_of_mem_support (Finsupp.support_smul (Finsupp.support_smul h2)))
  have hid := congrArg (PowerSeries.coeff p ∘ wordAlgLin eulerPowerSeries)
    (algShuffle3_pos_mul_block_sub_eq_sum s hs u v)
  dsimp only [Function.comp_apply] at hid
  rw [sub_eq_add_neg, ← neg_one_smul ℚ (((-1 : ℚ) ^ s) • R),
    coeff_p_eulerPowerSeriesLin_pos_mul F hsupp hp] at hid
  have hrhs_int :
      (PowerSeries.coeff p
        (wordAlgLin eulerPowerSeries
          (∑ i ∈ Finset.range s,
            ((-1 : ℚ) ^ i) •
              algShuffle3
                (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1 - i) *
                  (FreeMonoid.of .pos * u)) 1)
                (MonoidAlgebra.single (FreeMonoid.of .zero ^ i *
                  (FreeMonoid.of .pos * v)) 1)))).den.Coprime p := by
    rw [wordAlgLin_finset_sum, map_sum]; refine isPIntegral_sum fun i _ ↦ ?_
    rw [wordAlgLin_smul, algShuffle3_single, mul_one, wordAlgLin_list_sum, List.map_map]
    have hsh : ((wordShuffle3 (FreeMonoid.of .zero ^ (s - 1 - i) * (FreeMonoid.of .pos * u))
          (FreeMonoid.of .zero ^ i * (FreeMonoid.of .pos * v))).map
        (wordAlgLin eulerPowerSeries ∘ (MonoidAlgebra.single · 1))).sum =
        eulerPowerSeries (FreeMonoid.of .zero ^ (s - 1 - i) * (FreeMonoid.of .pos * u)) *
          eulerPowerSeries (FreeMonoid.of .zero ^ i * (FreeMonoid.of .pos * v)) := by
      rw [eulerPowerSeries_shuffle (isAdmissibleTailWord_zero_pow_pos_mul _ hu.1)
        (isAdmissibleTailWord_zero_pow_pos_mul _ hv)]
      congr 1; exact List.map_congr_left fun z _ ↦ by
        simp only [Function.comp_apply, wordAlgLin_single, one_smul]
    rw [hsh, PowerSeries.coeff_smul, smul_eq_mul]
    exact isPIntegral_mul (isPIntegral_neg_one_pow p i)
      (coeff_p_iter_mul_p_integral false (zero_pow_pos_mul_ne_one _ _)
        (zero_pow_pos_mul_ne_one _ _) hp)
  exact ratCast_zmod_eq_zero_of_one_div_mul_eq hp hid hrhs_int

/-- **Theorem 3.1(ii)** (`\ref{thm:FESshuffle}`, `main.tex` line 450):
$\zeta_{\mathcal{A}}((\mathbf{w}\mathbf{u}) \shuffle \mathbf{v}) =
  \zeta_{\mathcal{A}}(\mathbf{u} \shuffle \tau(\mathbf{w})\mathbf{v})$. -/
theorem finiteEulerSum_shuffle_concat {w u v : Word3}
    (hw : IsUnsignedWord w) (hu : IsUnsignedWord u) (hv : IsAdmissibleTailWord v) :
    finiteEulerSumLin (algShuffle3 (MonoidAlgebra.single (w * u) 1) (MonoidAlgebra.single v 1)) =
      finiteEulerSumLin (algShuffle3 (MonoidAlgebra.single u 1)
        (tauRev (MonoidAlgebra.single w 1) * MonoidAlgebra.single v 1)) := by
  obtain ⟨s, rfl⟩ := isUnsignedWord_to_posList hw
  clear hw
  induction s generalizing u v with
  | nil =>
    simp only [tauRev_def, coeffAddEquiv_single, Finsupp.sum_single_index, zero_smul]
    simp [tauRevWord_def, finiteEulerSumLin_eq_wordAlgLin]
  | cons a rest ih =>
    set w' := wordOfSignedList (rest.map SignedIndex.pos)
    have hw_eq : wordOfSignedList ((a :: rest).map SignedIndex.pos) =
        (FreeMonoid.of Letter3.zero ^ (a.1 - 1) * FreeMonoid.of Letter3.pos) * w' := by
      rw [List.map_cons, wordOfSignedList_cons, blockWordOfSigned_pos]
    have hu' : IsUnsignedWord (w' * u) :=
      isUnsignedWord_mul (isUnsignedWord_wordOfSignedList_pos rest) hu
    have hv' : IsAdmissibleTailWord
        (FreeMonoid.of Letter3.zero ^ (a.1 - 1) * (FreeMonoid.of Letter3.pos * v)) :=
      isAdmissibleTailWord_zero_pow_pos_mul (a.1 - 1) hv
    rw [hw_eq, mul_assoc, mul_assoc,
      finiteEulerSum_shuffle_shift a.1 a.pos hu' hv,
      ih (u := u)
        (v := FreeMonoid.of Letter3.zero ^ (a.1 - 1) * (FreeMonoid.of Letter3.pos * v))
        hu hv',
      ← hw_eq, tauRev_single_pos_cons a rest,
      smul_mul_assoc, algShuffle3_smul_right,
      finiteEulerSumLin_eq_wordAlgLin, finiteEulerSumLin_eq_wordAlgLin, wordAlgLin_smul]
    congr 2
    rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
    rfl

/-- **Theorem 3.1(i)** (`\ref{thm:FESshuffle}`, `main.tex` line 447):
$\zeta_{\mathcal{A}}(\mathbf{u} \shuffle \mathbf{v}) =
  \zeta_{\mathcal{A}}(\tau(\mathbf{u})\mathbf{v})$. -/
theorem finiteEulerSum_shuffle_eq_tauRev {u v : Word3}
    (hu : IsUnsignedWord u) (hv : IsAdmissibleTailWord v) :
    finiteEulerSumLin (algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) =
      finiteEulerSumLin (tauRev (MonoidAlgebra.single u 1) * MonoidAlgebra.single v 1) := by
  have h1 := finiteEulerSum_shuffle_concat hu ⟨Or.inl rfl, by simp⟩ hv
  have hone : (MonoidAlgebra.single (1 : Word3) (1 : ℚ)) = 1 := rfl
  rwa [mul_one, hone, algShuffle3_one_left] at h1

/-- **Theorem 3.2(iii)** (`\ref{thm:FMTVshuffle}`, `main.tex` line 489):
$T_{\mathcal{A}}((\mathtt{y}_0^{s-1}\mathtt{y}_1 \mathbf{u}) \shuffle \mathbf{v}) =
  (-1)^s T_{\mathcal{A}}(\mathbf{u} \shuffle (\mathtt{y}_0^{s-1}\mathtt{y}_1 \mathbf{v}))$
when $\mathrm{dep}(\mathbf{u}) + \mathrm{dep}(\mathbf{v})$ is odd. -/
theorem finiteAltMultipleT_shuffle_shift (s : ℕ) (hs : 1 ≤ s) {u v : Word3}
    (hu : IsUnsignedWord u) (hv : IsAdmissibleTailWord v)
    (hodd : Odd (wordDepth u + wordDepth v)) :
    finiteAltMultipleTLin
        (algShuffle3
          (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1) * (FreeMonoid.of .pos * u)) 1)
          (MonoidAlgebra.single v 1)) =
      ((-1 : ℚ) ^ s) •
        finiteAltMultipleTLin
          (algShuffle3 (MonoidAlgebra.single u 1)
            (MonoidAlgebra.single
              (FreeMonoid.of .zero ^ (s - 1) * (FreeMonoid.of .pos * v)) 1)) := by
  set L := algShuffle3
    (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1) * (FreeMonoid.of .pos * u)) 1)
    (MonoidAlgebra.single v 1)
  set R := algShuffle3 (MonoidAlgebra.single u 1)
    (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1) * (FreeMonoid.of .pos * v)) 1)
  set F := L + (-1 : ℚ) • ((-1 : ℚ) ^ s) • R
  have hF_int : ∀ (p : {p : ℕ // p.Prime}) (w : Word3),
      w ∈ (wordAlgFinsupp F).support → (wordAlgFinsupp F w).den.Coprime p.1 := by
    intro p w _
    have hcoeff : wordAlgFinsupp F w =
        wordAlgFinsupp L w + (-1 : ℚ) * (((-1 : ℚ) ^ s) * wordAlgFinsupp R w) := by
      simp [F, map_add]
    rw [hcoeff]
    exact isPIntegral_add (isPIntegral_algShuffle3_single _ _ w p.1)
      (isPIntegral_mul (by norm_num)
        (isPIntegral_mul (isPIntegral_neg_one_pow p.1 s)
          (isPIntegral_algShuffle3_single _ _ w p.1)))
  have hlinF : wordAlgLin finiteAltMultipleTWord F =
      wordAlgLin finiteAltMultipleTWord L +
        (-1 : ℚ) • ((-1 : ℚ) ^ s) • wordAlgLin finiteAltMultipleTWord R := by
    change wordAlgLin finiteAltMultipleTWord (L + (-1 : ℚ) • ((-1 : ℚ) ^ s) • R) = _
    rw [wordAlgLin_add, wordAlgLin_smul, wordAlgLin_smul]
  simp only [finiteAltMultipleTLin_eq_wordAlgLin]
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℚ, ← hlinF,
    ← finiteAltMultipleTLin_eq_wordAlgLin, mkKanekoZagier_finiteAltMultipleTLin F hF_int]
  refine mkKanekoZagier_eq_zero_of_forall_odd_prime fun p hp2 ↦ ?_
  rcases p with ⟨p, hp⟩; have : Fact p.Prime := ⟨hp⟩; dsimp only at hp2 ⊢
  obtain ⟨k, hk⟩ := hodd
  have hsupp : ∀ w ∈ (wordAlgFinsupp F).support, IsAdmissibleTailWord w ∧ Even (wordDepth w) := by
    intro w hw
    have hw' : w ∈ (wordAlgFinsupp L + (-1 : ℚ) • ((-1 : ℚ) ^ s) • wordAlgFinsupp R).support := by
      simpa [F, map_add, map_smul] using hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw') with h1 | h2
    · have hm := mem_wordShuffle3_of_mem_support h1
      refine ⟨isAdmissibleTailWord_of_mem_wordShuffle3
        (isAdmissibleTailWord_zero_pow_pos_mul _ hu.1) hv hm, ⟨k + 1, ?_⟩⟩
      rw [wordDepth_of_mem_wordShuffle3 hm, wordDepth_zero_pow_pos_mul]; omega
    · have hm := mem_wordShuffle3_of_mem_support
        (Finsupp.support_smul (Finsupp.support_smul h2))
      refine ⟨isAdmissibleTailWord_of_mem_wordShuffle3 hu.1
        (isAdmissibleTailWord_zero_pow_pos_mul _ hv) hm, ⟨k + 1, ?_⟩⟩
      rw [wordDepth_of_mem_wordShuffle3 hm, wordDepth_zero_pow_pos_mul]; omega
  have hid := congrArg (PowerSeries.coeff p ∘ wordAlgLin altTPowerSeries)
    (algShuffle3_pos_mul_block_sub_eq_sum s hs u v)
  dsimp only [Function.comp_apply] at hid
  rw [sub_eq_add_neg, ← neg_one_smul ℚ (((-1 : ℚ) ^ s) • R),
    coeff_p_altTPowerSeriesLin_pos_mul F hsupp hp hp2] at hid
  have hrhs_int :
      (PowerSeries.coeff p
        (wordAlgLin altTPowerSeries
          (∑ i ∈ Finset.range s,
            ((-1 : ℚ) ^ i) •
              algShuffle3
                (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1 - i) *
                  (FreeMonoid.of .pos * u)) 1)
                (MonoidAlgebra.single (FreeMonoid.of .zero ^ i *
                  (FreeMonoid.of .pos * v)) 1)))).den.Coprime p := by
    rw [wordAlgLin_finset_sum, map_sum]; refine isPIntegral_sum fun i _ ↦ ?_
    rw [wordAlgLin_smul, algShuffle3_single, mul_one, wordAlgLin_list_sum, List.map_map]
    have hsh : ((wordShuffle3 (FreeMonoid.of .zero ^ (s - 1 - i) * (FreeMonoid.of .pos * u))
          (FreeMonoid.of .zero ^ i * (FreeMonoid.of .pos * v))).map
        (wordAlgLin altTPowerSeries ∘ (MonoidAlgebra.single · 1))).sum =
        altTPowerSeries (FreeMonoid.of .zero ^ (s - 1 - i) * (FreeMonoid.of .pos * u)) *
          altTPowerSeries (FreeMonoid.of .zero ^ i * (FreeMonoid.of .pos * v)) := by
      rw [altTPowerSeries_shuffle (isAdmissibleTailWord_zero_pow_pos_mul _ hu.1)
        (isAdmissibleTailWord_zero_pow_pos_mul _ hv)]
      congr 1; exact List.map_congr_left fun z _ ↦ by
        simp only [Function.comp_apply, wordAlgLin_single, one_smul]
    rw [hsh, PowerSeries.coeff_smul, smul_eq_mul]
    exact isPIntegral_mul (isPIntegral_neg_one_pow p i)
      (coeff_p_iter_mul_p_integral true (zero_pow_pos_mul_ne_one _ _)
        (zero_pow_pos_mul_ne_one _ _) hp)
  exact ratCast_zmod_eq_zero_of_one_div_mul_eq hp hid hrhs_int

/-- **Theorem 3.2(ii)** (`\ref{thm:FMTVshuffle}`, `main.tex` line 486):
$T_{\mathcal{A}}((\mathbf{w}\mathbf{u}) \shuffle \mathbf{v}) =
  T_{\mathcal{A}}(\mathbf{u} \shuffle \tau(\mathbf{w})\mathbf{v})$
when $\mathrm{dep}(\mathbf{u}) + \mathrm{dep}(\mathbf{v}) + \mathrm{dep}(\mathbf{w})$
is even. -/
theorem finiteAltMultipleT_shuffle_concat {w u v : Word3}
    (hw : IsUnsignedWord w) (hu : IsUnsignedWord u) (hv : IsAdmissibleTailWord v)
    (heven : Even (wordDepth u + wordDepth v + wordDepth w)) :
    finiteAltMultipleTLin
        (algShuffle3 (MonoidAlgebra.single (w * u) 1) (MonoidAlgebra.single v 1)) =
      finiteAltMultipleTLin (algShuffle3 (MonoidAlgebra.single u 1)
        (tauRev (MonoidAlgebra.single w 1) * MonoidAlgebra.single v 1)) := by
  obtain ⟨s, rfl⟩ := isUnsignedWord_to_posList hw
  clear hw
  induction s generalizing u v with
  | nil =>
    simp only [tauRev_def, coeffAddEquiv_single, Finsupp.sum_single_index, zero_smul]
    simp [tauRevWord_def, finiteAltMultipleTLin_eq_wordAlgLin]
  | cons a rest ih =>
    set w' := wordOfSignedList (rest.map SignedIndex.pos)
    have hw_eq : wordOfSignedList ((a :: rest).map SignedIndex.pos) =
        (FreeMonoid.of Letter3.zero ^ (a.1 - 1) * FreeMonoid.of Letter3.pos) * w' := by
      rw [List.map_cons, wordOfSignedList_cons, blockWordOfSigned_pos]
    have hu' : IsUnsignedWord (w' * u) :=
      isUnsignedWord_mul (isUnsignedWord_wordOfSignedList_pos rest) hu
    have hv' : IsAdmissibleTailWord
        (FreeMonoid.of Letter3.zero ^ (a.1 - 1) * (FreeMonoid.of Letter3.pos * v)) :=
      isAdmissibleTailWord_zero_pow_pos_mul (a.1 - 1) hv
    have hd_step : wordDepth (wordOfSignedList ((a :: rest).map SignedIndex.pos)) =
        wordDepth w' + 1 := by
      rw [wordDepth_wordOfSignedList, List.length_map, List.length_cons]
      simp [w', wordDepth_wordOfSignedList]
    have hodd' : Odd (wordDepth (w' * u) + wordDepth v) := by
      obtain ⟨k, hk⟩ := heven; rw [hd_step] at hk
      refine ⟨k - 1, ?_⟩; rw [wordDepth_mul]; omega
    have heven' : Even (wordDepth u +
        wordDepth (FreeMonoid.of Letter3.zero ^ (a.1 - 1) * (FreeMonoid.of Letter3.pos * v)) +
        wordDepth w') := by
      obtain ⟨k, hk⟩ := heven; rw [hd_step] at hk
      refine ⟨k, ?_⟩; rw [wordDepth_zero_pow_pos_mul]; omega
    rw [tauRev_single_pos_cons a rest, hw_eq, mul_assoc, mul_assoc,
      finiteAltMultipleT_shuffle_shift a.1 a.pos hu' hv hodd',
      ih (u := u)
        (v := FreeMonoid.of Letter3.zero ^ (a.1 - 1) * (FreeMonoid.of Letter3.pos * v))
        hu hv' heven',
      smul_mul_assoc, algShuffle3_smul_right,
      finiteAltMultipleTLin_eq_wordAlgLin, finiteAltMultipleTLin_eq_wordAlgLin, wordAlgLin_smul]
    congr 2
    rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
    rfl

/-- **Theorem 3.2(i)** (`\ref{thm:FMTVshuffle}`, `main.tex` line 483):
$T_{\mathcal{A}}(\mathbf{u} \shuffle \mathbf{v}) =
  T_{\mathcal{A}}(\tau(\mathbf{u})\mathbf{v})$
when $\mathrm{dep}(\mathbf{u}) + \mathrm{dep}(\mathbf{v})$ is even. -/
theorem finiteAltMultipleT_shuffle_eq_tauRev {u v : Word3}
    (hu : IsUnsignedWord u) (hv : IsAdmissibleTailWord v)
    (heven : Even (wordDepth u + wordDepth v)) :
    finiteAltMultipleTLin (algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) =
      finiteAltMultipleTLin (tauRev (MonoidAlgebra.single u 1) * MonoidAlgebra.single v 1) := by
  have h1 := finiteAltMultipleT_shuffle_concat hu ⟨Or.inl rfl, by simp⟩ hv
    (by rw [wordDepth_one, zero_add, add_comm]; exact heven)
  have hone : (MonoidAlgebra.single (1 : Word3) (1 : ℚ)) = 1 := rfl
  rwa [mul_one, hone, algShuffle3_one_left] at h1

end LinearShuffleTheorems

end Papers.arxiv_2403_18075

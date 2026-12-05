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

public import Papers.arxiv_2403_18075.FiniteCatalan

/-!
# Generating Set of $\mathsf{FAMTV}_2$ and Evaluation of $T_{\mathcal{A}}(1, \overline{1})$

This module completes the formalization of Proposition 4.5 ($w = 2$, `main.tex` lines 1032--1060)
from Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating)
Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

1. Primewise $\mathbb{Z}/p\mathbb{Z}[i]$ cyclotomic-root-at-$i$ arithmetic (`ZModI`, `zL1`, `zL2`,
   `zL11`, `zSlt`) establishing $2 T_p(1, \overline{1}) \equiv -T_p(\overline{2}) \pmod p$ for
   all primes $p > 3$ (`descTruncatedAltT_one_neg_one_eq`).
2. Evaluation $T_{\mathcal{A}}(1, \overline{1}) = -\frac{1}{2} G_{\mathcal{A}}$
   (`finiteAltMultipleT_one_neg_one`).
3. Complete generating set $\mathsf{FAMTV}_2 = \langle G_{\mathcal{A}}, (-1)^{p'} G_{\mathcal{A}}
   \rangle$ (`famtvSubspace_two_eq_span`).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

/-! ### Evaluation of $T_{\mathcal{A}}(1, \overline{1})$ and Generating Set of
$\mathsf{FAMTV}_2$ -/

section FAMTVSpaceWeightTwo

private structure ZModI (p : ℕ) where
  re : ZMod p
  im : ZMod p
  deriving DecidableEq

@[ext]
private lemma ZModI.ext {p : ℕ} {a b : ZModI p} (hre : a.re = b.re) (him : a.im = b.im) :
    a = b := by
  cases a; cases b; simp only at hre him; subst hre; subst him; rfl

private instance instZeroZModI (p : ℕ) : Zero (ZModI p) := ⟨⟨0, 0⟩⟩
private instance instOneZModI (p : ℕ) : One (ZModI p) := ⟨⟨1, 0⟩⟩
private instance instAddZModI (p : ℕ) : Add (ZModI p) := ⟨fun a b ↦ ⟨a.re + b.re, a.im + b.im⟩⟩
private instance instNegZModI (p : ℕ) : Neg (ZModI p) := ⟨fun a ↦ ⟨-a.re, -a.im⟩⟩
private instance instSubZModI (p : ℕ) : Sub (ZModI p) := ⟨fun a b ↦ ⟨a.re - b.re, a.im - b.im⟩⟩
private instance instMulZModI (p : ℕ) : Mul (ZModI p) :=
  ⟨fun a b ↦ ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
private instance instNatCastZModI (p : ℕ) : NatCast (ZModI p) := ⟨fun n ↦ ⟨(n : ZMod p), 0⟩⟩
private instance instIntCastZModI (p : ℕ) : IntCast (ZModI p) := ⟨fun n ↦ ⟨(n : ZMod p), 0⟩⟩

@[simp] private lemma ZModI.zero_re (p : ℕ) : (0 : ZModI p).re = 0 := rfl
@[simp] private lemma ZModI.zero_im (p : ℕ) : (0 : ZModI p).im = 0 := rfl
@[simp] private lemma ZModI.one_re (p : ℕ) : (1 : ZModI p).re = 1 := rfl
@[simp] private lemma ZModI.one_im (p : ℕ) : (1 : ZModI p).im = 0 := rfl
@[simp] private lemma ZModI.add_re {p : ℕ} (a b : ZModI p) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma ZModI.add_im {p : ℕ} (a b : ZModI p) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma ZModI.neg_re {p : ℕ} (a : ZModI p) : (-a).re = -a.re := rfl
@[simp] private lemma ZModI.neg_im {p : ℕ} (a : ZModI p) : (-a).im = -a.im := rfl
@[simp] private lemma ZModI.sub_re {p : ℕ} (a b : ZModI p) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma ZModI.sub_im {p : ℕ} (a b : ZModI p) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma ZModI.mul_re {p : ℕ} (a b : ZModI p) :
    (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] private lemma ZModI.mul_im {p : ℕ} (a b : ZModI p) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] private lemma ZModI.natCast_re (p n : ℕ) : ((n : ZModI p)).re = (n : ZMod p) := rfl
@[simp] private lemma ZModI.natCast_im (p n : ℕ) : ((n : ZModI p)).im = 0 := rfl
@[simp] private lemma ZModI.intCast_re (p : ℕ) (n : ℤ) : ((n : ZModI p)).re = (n : ZMod p) := rfl
@[simp] private lemma ZModI.intCast_im (p : ℕ) (n : ℤ) : ((n : ZModI p)).im = 0 := rfl

private instance instCommRingZModI (p : ℕ) : CommRing (ZModI p) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.cast_negSucc]

private def ZModI.I (p : ℕ) : ZModI p := ⟨0, 1⟩
private def ZModI.conj {p : ℕ} (a : ZModI p) : ZModI p := ⟨a.re, -a.im⟩
private def ZModI.ofZ {p : ℕ} (x : ZMod p) : ZModI p := ⟨x, 0⟩

@[simp] private lemma ZModI.I_re (p : ℕ) : (ZModI.I p).re = 0 := rfl
@[simp] private lemma ZModI.I_im (p : ℕ) : (ZModI.I p).im = 1 := rfl
@[simp] private lemma ZModI.conj_re {p : ℕ} (a : ZModI p) : a.conj.re = a.re := rfl
@[simp] private lemma ZModI.conj_im {p : ℕ} (a : ZModI p) : a.conj.im = -a.im := rfl
@[simp] private lemma ZModI.ofZ_re {p : ℕ} (x : ZMod p) : (ZModI.ofZ x).re = x := rfl
@[simp] private lemma ZModI.ofZ_im {p : ℕ} (x : ZMod p) : (ZModI.ofZ x).im = 0 := rfl

private lemma ZModI.I_sq (p : ℕ) : ZModI.I p * ZModI.I p = -1 := by ext <;> simp
private lemma ZModI.conj_add {p : ℕ} (a b : ZModI p) : (a + b).conj = a.conj + b.conj := by
  ext <;> simp [add_comm]
private lemma ZModI.conj_mul {p : ℕ} (a b : ZModI p) : (a * b).conj = a.conj * b.conj := by
  ext
  · simp
  · simp; ring
private lemma ZModI.conj_pow {p : ℕ} (a : ZModI p) (n : ℕ) : (a ^ n).conj = a.conj ^ n := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, pow_succ, ZModI.conj_mul, ih]
private lemma ZModI.conj_ofZ {p : ℕ} (x : ZMod p) : (ZModI.ofZ x).conj = ZModI.ofZ x := by
  ext <;> simp
private lemma ZModI.conj_I (p : ℕ) : (ZModI.I p).conj = -ZModI.I p := by ext <;> simp
private lemma ZModI.ofZ_add {p : ℕ} (x y : ZMod p) :
    ZModI.ofZ (x + y) = ZModI.ofZ x + ZModI.ofZ y := by ext <;> simp
private lemma ZModI.ofZ_mul {p : ℕ} (x y : ZMod p) :
    ZModI.ofZ (x * y) = ZModI.ofZ x * ZModI.ofZ y := by ext <;> simp
private lemma ZModI.ofZ_sum {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ZMod p) :
    (∑ i ∈ s, ZModI.ofZ (f i)) = ZModI.ofZ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, ZModI.ofZ_add]
private lemma ZModI.sum_re {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ZModI p) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ZModI.add_re, ih]
private lemma ZModI.sum_im {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ZModI p) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ZModI.add_im, ih]

private lemma ZModI.I_pow_cases (p k : ℕ) :
    (ZModI.I p) ^ k =
      if k % 2 = 0 then ZModI.ofZ ((-1 : ZMod p) ^ (k / 2))
      else ZModI.ofZ ((-1 : ZMod p) ^ (k / 2)) * ZModI.I p := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h0 : (r + r) % 2 = 0 := by omega
      have h1 : (r + r + 1) % 2 = 1 := by omega
      have hd0 : (r + r) / 2 = r := by omega
      have hd1 : (r + r + 1) / 2 = r := by omega
      simp [h0, h1, hd0, hd1]
    · have h0 : (2 * r + 1) % 2 = 1 := by omega
      have h1 : (2 * r + 1 + 1) % 2 = 0 := by omega
      have hd0 : (2 * r + 1) / 2 = r := by omega
      have hd1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      simp only [h0, one_ne_zero, ↓reduceIte, h1, hd0, hd1, pow_succ]
      ext <;> simp

private def zL1 (p : ℕ) (x : ZModI p) : ZModI p :=
  ∑ k ∈ Finset.Ico 1 p, x ^ k * ZModI.ofZ ((k : ZMod p)⁻¹)

private def zL2 (p : ℕ) (x : ZModI p) : ZModI p :=
  ∑ k ∈ Finset.Ico 1 p, x ^ k * ZModI.ofZ (((k : ZMod p) ^ 2)⁻¹)

private def zL11 (p : ℕ) (x y : ZModI p) : ZModI p :=
  ∑ k₁ ∈ Finset.Ico 1 p, ∑ k₂ ∈ Finset.Ico 1 k₁,
    x ^ k₁ * y ^ k₂ * ZModI.ofZ ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹)

private def zSlt (p : ℕ) (u v : ZModI p) : ZModI p :=
  ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 (p - a),
    u ^ a * v ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹)

private lemma zL1_conj {p : ℕ} (x : ZModI p) : (zL1 p x).conj = zL1 p x.conj := by
  dsimp [zL1]
  induction Finset.Ico 1 p using Finset.induction_on with
  | empty => ext <;> simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ZModI.conj_add, ih,
      ZModI.conj_mul, ZModI.conj_pow, ZModI.conj_ofZ]

private lemma zL11_conj {p : ℕ} (x y : ZModI p) :
    (zL11 p x y).conj = zL11 p x.conj y.conj := by
  dsimp [zL11]
  have hsum : ∀ (S : Finset ℕ) (f : ℕ → ZModI p),
      (∑ i ∈ S, f i).conj = ∑ i ∈ S, (f i).conj := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => ext <;> simp
    | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ZModI.conj_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [ZModI.conj_mul, ZModI.conj_mul, ZModI.conj_pow, ZModI.conj_pow, ZModI.conj_ofZ]

private lemma zSlt_conj {p : ℕ} (u v : ZModI p) :
    (zSlt p u v).conj = zSlt p u.conj v.conj := by
  dsimp [zSlt]
  have hsum : ∀ (S : Finset ℕ) (f : ℕ → ZModI p),
      (∑ i ∈ S, f i).conj = ∑ i ∈ S, (f i).conj := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => ext <;> simp
    | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ZModI.conj_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ZModI.conj_mul, ZModI.conj_mul, ZModI.conj_pow, ZModI.conj_pow, ZModI.conj_ofZ]

private lemma sum_Ico_sigma_bij {M : Type*} [AddCommMonoid M]
    (a₁ a₂ : ℕ) (b₁ c₁ : ℕ → ℕ) (d₁ d₂ : ℕ) (b₂ c₂ : ℕ → ℕ)
    (f g : ℕ → ℕ → M) (fwd inv : ℕ → ℕ → ℕ × ℕ)
    (hfwd : ∀ x y, a₁ ≤ x → x < a₂ → b₁ x ≤ y → y < c₁ x →
      d₁ ≤ (fwd x y).1 ∧ (fwd x y).1 < d₂ ∧
      b₂ (fwd x y).1 ≤ (fwd x y).2 ∧ (fwd x y).2 < c₂ (fwd x y).1 ∧
      inv (fwd x y).1 (fwd x y).2 = (x, y))
    (hinv : ∀ u v, d₁ ≤ u → u < d₂ → b₂ u ≤ v → v < c₂ u →
      a₁ ≤ (inv u v).1 ∧ (inv u v).1 < a₂ ∧
      b₁ (inv u v).1 ≤ (inv u v).2 ∧ (inv u v).2 < c₁ (inv u v).1 ∧
      fwd (inv u v).1 (inv u v).2 = (u, v))
    (heq : ∀ x y, a₁ ≤ x → x < a₂ → b₁ x ≤ y → y < c₁ x →
      f x y = g (fwd x y).1 (fwd x y).2) :
    (∑ x ∈ Finset.Ico a₁ a₂, ∑ y ∈ Finset.Ico (b₁ x) (c₁ x), f x y) =
      ∑ u ∈ Finset.Ico d₁ d₂, ∑ v ∈ Finset.Ico (b₂ u) (c₂ u), g u v := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun t _ ↦ ⟨(fwd t.1 t.2).1, (fwd t.1 t.2).2⟩)
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun q hq ↦ ?_) (fun t ht ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_Ico] at ht ⊢
    obtain ⟨h1, h2, h3, h4, _⟩ := hfwd t.1 t.2 ht.1.1 ht.1.2 ht.2.1 ht.2.2
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · simp only [Finset.mem_sigma, Finset.mem_Ico] at ht₁ ht₂
    have hinv1 := (hfwd t₁.1 t₁.2 ht₁.1.1 ht₁.1.2 ht₁.2.1 ht₁.2.2).2.2.2.2
    have hinv2 := (hfwd t₂.1 t₂.2 ht₂.1.1 ht₂.1.2 ht₂.2.1 ht₂.2.2).2.2.2.2
    have hp : fwd t₁.1 t₁.2 = fwd t₂.1 t₂.2 :=
      Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
    have hxy : (t₁.1, t₁.2) = (t₂.1, t₂.2) := by rw [← hinv1, hp, hinv2]
    exact Sigma.ext (congrArg Prod.fst hxy) (heq_of_eq (congrArg Prod.snd hxy))
  · simp only [Finset.mem_sigma, Finset.mem_Ico] at hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hinv q.1 q.2 hq.1.1 hq.1.2 hq.2.1 hq.2.2
    refine ⟨⟨(inv q.1 q.2).1, (inv q.1 q.2).2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, Finset.mem_Ico.mpr ⟨h3, h4⟩⟩, ?_⟩
    exact Sigma.ext (congrArg Prod.fst h5) (heq_of_eq (congrArg Prod.snd h5))
  · simp only [Finset.mem_sigma, Finset.mem_Ico] at ht
    exact heq t.1 t.2 ht.1.1 ht.1.2 ht.2.1 ht.2.2

private lemma zL1_one_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) : zL1 p 1 = 0 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have hsym : zL1 p 1 = -zL1 p 1 := by
    dsimp [zL1]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ p - k)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega,
        by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
      (fun m hm ↦ ⟨p - m, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hm; omega,
        by have := Finset.mem_Ico.mp hm; omega⟩,
        by have := Finset.mem_Ico.mp hm; omega⟩)
      (fun k hk ↦ ?_)
    have hk_lt : k < p := (Finset.mem_Ico.mp hk).2
    simp only [one_pow, one_mul]
    ext <;> simp [Nat.cast_sub hk_lt.le, inv_neg]
  have h2z : (((2 : ℕ) : ZModI p)) * zL1 p 1 = 0 := by
    change (2 : ZModI p) * zL1 p 1 = 0
    rw [two_mul]; nth_rw 2 [hsym]; simp
  ext
  · have hre := congrArg ZModI.re h2z
    simp only [ZModI.mul_re, ZModI.natCast_re, ZModI.natCast_im, zero_mul, sub_zero,
      ZModI.zero_re] at hre
    exact (mul_eq_zero.mp hre).resolve_left h2ne
  · have him := congrArg ZModI.im h2z
    simp only [ZModI.mul_im, ZModI.natCast_re, ZModI.natCast_im, zero_mul, add_zero,
      ZModI.zero_im] at him
    exact (mul_eq_zero.mp him).resolve_left h2ne

private lemma zL2_one_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : zL2 p 1 = 0 := by
  have hp : p.Prime := Fact.out
  have hfull : (∑ k ∈ Finset.Ico 1 p, (((k : ZMod p) ^ 2)⁻¹)) = 0 := by
    have h0 := truncatedMultipleHarmonicSum_zmod_depth_one_eq_zero (p := p) ![2]
      (by simp) (by simp; omega)
    rw [truncatedMultipleHarmonicSum_depth_one, Matrix.cons_val_zero] at h0
    have hIco : Finset.Ico 1 p = Finset.Icc 1 (p - 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    exact h0
  dsimp [zL2]
  simp only [one_pow, one_mul]
  rw [ZModI.ofZ_sum, hfull]
  ext <;> simp

private lemma zL2_neg_one_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : zL2 p (-1) = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set N : ℕ := (p - 1) / 2
  have hp1 : p - 1 = 2 * N := by omega
  have hIco : Finset.Ico 1 p = Finset.Icc 1 (2 * N) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum : (∑ k ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ k * ((k : ZMod p) ^ 2)⁻¹) = 0 := by
    rw [hIco, sum_Icc_two_mul_neg_one_pow]
    have hfull : (∑ k ∈ Finset.Icc 1 (2 * N), ((k : ZMod p) ^ 2)⁻¹) = 0 := by
      rw [← hp1]
      have h0 := truncatedMultipleHarmonicSum_zmod_depth_one_eq_zero (p := p) ![2]
        (by simp) (by simp; omega)
      rwa [truncatedMultipleHarmonicSum_depth_one, Matrix.cons_val_zero] at h0
    have hhalf_sq : (∑ j ∈ Finset.Icc 1 N, (((2 * j : ℕ) : ZMod p) ^ 2)⁻¹) =
        (4 : ZMod p)⁻¹ * ∑ j ∈ Finset.Icc 1 N, (j : ZMod p) ^ (p - 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjp : j < p := by have := (Finset.mem_Icc.mp hj).2; omega
      have hjne : (j : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h0
        have := Nat.le_of_dvd hj1 hd; omega
      have hinv : (((j : ZMod p) ^ 2)⁻¹) = (j : ZMod p) ^ (p - 3) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_add, show 2 + (p - 3) = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hjne]
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv, hinv, show (2 : ZMod p) ^ 2 = 4 by ring]
    have hzero : (∑ j ∈ Finset.Icc 1 N, (j : ZMod p) ^ (p - 3)) = 0 := by
      have hsum_pow := sum_Icc_half_pow_zmod (p := p) (e := p - 3) (by omega) (by omega) (by omega)
      have hev : Even (p - 3) := ⟨N - 1, by omega⟩
      have hne : p - 3 ≠ p - 1 := by omega
      simpa [hne, hev] using hsum_pow
    rw [hfull, hhalf_sq, hzero, mul_zero, mul_zero, sub_zero]
  dsimp [zL2]
  have hcast : ∀ k : ℕ, (-1 : ZModI p) ^ k * ZModI.ofZ (((k : ZMod p) ^ 2)⁻¹) =
      ZModI.ofZ ((-1 : ZMod p) ^ k * ((k : ZMod p) ^ 2)⁻¹) := by
    intro k
    have hp1' : (-1 : ZModI p) ^ k = ZModI.ofZ ((-1 : ZMod p) ^ k) := by
      induction k with
      | zero => ext <;> simp
      | succ k ih => rw [pow_succ, pow_succ, ih]; ext <;> simp
    rw [hp1', ZModI.ofZ_mul]
  simp_rw [hcast]
  rw [ZModI.ofZ_sum, hsum]
  ext <;> simp

private lemma zL1_I_symm {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    zL1 p (ZModI.I p) =
      -ZModI.ofZ ((-1 : ZMod p) ^ ((p - 1) / 2)) * ZModI.I p * zL1 p (-ZModI.I p) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set N : ℕ := (p - 1) / 2
  have hIp : (ZModI.I p) ^ p = ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p := by
    rw [ZModI.I_pow_cases, ite_eq_right (by omega), show p / 2 = N by omega]
  have hmIp : (-ZModI.I p) ^ p = -ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p := by
    rw [Odd.neg_pow ⟨N, by omega⟩, hIp]; ring
  dsimp [zL1]
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ p - k)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega,
      by have := Finset.mem_Ico.mp hk; omega⟩)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
    (fun m hm ↦ ⟨p - m, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hm; omega,
      by have := Finset.mem_Ico.mp hm; omega⟩,
      by have := Finset.mem_Ico.mp hm; omega⟩)
    (fun k hk ↦ ?_)
  have hkp : k < p := (Finset.mem_Ico.mp hk).2
  have hinv_neg : (((p - k : ℕ) : ZMod p)⁻¹) = -((k : ZMod p)⁻¹) := by
    rw [Nat.cast_sub hkp.le, ZMod.natCast_self, zero_sub, inv_neg]
  have hpow : (-ZModI.I p) ^ (p - k) = (-ZModI.I p) ^ p * (ZModI.I p) ^ k := by
    have hmul_eq : (-ZModI.I p) ^ (p - k) * (-ZModI.I p) ^ k = (-ZModI.I p) ^ p := by
      rw [← pow_add, Nat.sub_add_cancel hkp.le]
    have hprod_id : (ZModI.I p) ^ k * (-ZModI.I p) ^ k = 1 := by
      rw [← mul_pow]
      have hmi : ZModI.I p * (-ZModI.I p) = 1 := by rw [mul_neg, ZModI.I_sq, neg_neg]
      rw [hmi, one_pow]
    calc (-ZModI.I p) ^ (p - k)
        = (-ZModI.I p) ^ (p - k) * ((-ZModI.I p) ^ k * (ZModI.I p) ^ k) := by
            rw [mul_comm ((-ZModI.I p) ^ k), hprod_id, mul_one]
      _ = ((-ZModI.I p) ^ (p - k) * (-ZModI.I p) ^ k) * (ZModI.I p) ^ k := by ring
      _ = (-ZModI.I p) ^ p * (ZModI.I p) ^ k := by rw [hmul_eq]
  have heps2 : ((-1 : ZMod p) ^ N) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hsq : ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p *
      (ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p) = -1 := by
    calc ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p *
          (ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p)
        = (ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.ofZ ((-1 : ZMod p) ^ N)) *
            (ZModI.I p * ZModI.I p) := by ring
      _ = ZModI.ofZ (((-1 : ZMod p) ^ N) ^ 2) * (ZModI.I p * ZModI.I p) := by
            rw [← ZModI.ofZ_mul, sq]
      _ = -1 := by rw [heps2, ZModI.I_sq]; ext <;> simp
  rw [hpow, hmIp, hinv_neg]
  have hneg_ofZ : ZModI.ofZ (-((k : ZMod p)⁻¹)) = -ZModI.ofZ ((k : ZMod p)⁻¹) := by
    ext <;> simp
  rw [hneg_ofZ]
  calc (ZModI.I p) ^ k * ZModI.ofZ ((k : ZMod p)⁻¹)
      = -(ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p *
          (ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p)) *
          ((ZModI.I p) ^ k * ZModI.ofZ ((k : ZMod p)⁻¹)) := by
            rw [hsq, neg_neg, one_mul]
    _ = -ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p *
          (-ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p * (ZModI.I p) ^ k *
            -ZModI.ofZ ((k : ZMod p)⁻¹)) := by ring

private lemma zL1_mul_zL1 {p : ℕ} [Fact p.Prime] (x y : ZModI p) :
    zL1 p x * zL1 p y = zL11 p x y + zL11 p y x + zL2 p (x * y) := by
  dsimp [zL1, zL11, zL2]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ k₁ ∈ Finset.Ico 1 p,
      (∑ k₂ ∈ Finset.Ico 1 p,
        x ^ k₁ * ZModI.ofZ ((k₁ : ZMod p)⁻¹) * (y ^ k₂ * ZModI.ofZ ((k₂ : ZMod p)⁻¹))) =
      (∑ k₂ ∈ Finset.Ico 1 k₁, x ^ k₁ * y ^ k₂ * ZModI.ofZ ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹)) +
      (∑ k₂ ∈ Finset.Ico (k₁ + 1) p,
        y ^ k₂ * x ^ k₁ * ZModI.ofZ ((k₂ : ZMod p)⁻¹ * (k₁ : ZMod p)⁻¹)) +
      (x * y) ^ k₁ * ZModI.ofZ (((k₁ : ZMod p) ^ 2)⁻¹) := by
    intro k₁ hk₁
    have hk1_lo : 1 ≤ k₁ := (Finset.mem_Ico.mp hk₁).1
    have hk1_hi : k₁ < p := (Finset.mem_Ico.mp hk₁).2
    have hdecomp : Finset.Ico 1 p =
        Finset.Ico 1 k₁ ∪ insert k₁ (Finset.Ico (k₁ + 1) p) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
    have hdisj1 :
        Disjoint (Finset.Ico 1 k₁) (insert k₁ (Finset.Ico (k₁ + 1) p)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Ico, Finset.mem_insert] at hm1 hm2; omega
    have hdisj2 : k₁ ∉ Finset.Ico (k₁ + 1) p := by simp
    rw [hdecomp, Finset.sum_union hdisj1, Finset.sum_insert hdisj2]
    have ht1 : ∀ k₂ ∈ Finset.Ico 1 k₁,
        x ^ k₁ * ZModI.ofZ ((k₁ : ZMod p)⁻¹) * (y ^ k₂ * ZModI.ofZ ((k₂ : ZMod p)⁻¹)) =
        x ^ k₁ * y ^ k₂ * ZModI.ofZ ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹) := by
      intro k₂ _
      calc x ^ k₁ * ZModI.ofZ ((k₁ : ZMod p)⁻¹) * (y ^ k₂ * ZModI.ofZ ((k₂ : ZMod p)⁻¹))
          = x ^ k₁ * y ^ k₂ * (ZModI.ofZ ((k₁ : ZMod p)⁻¹) * ZModI.ofZ ((k₂ : ZMod p)⁻¹)) := by
              ring
        _ = x ^ k₁ * y ^ k₂ * ZModI.ofZ ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹) := by
              rw [← ZModI.ofZ_mul]
    have ht2 : ∀ k₂ ∈ Finset.Ico (k₁ + 1) p,
        x ^ k₁ * ZModI.ofZ ((k₁ : ZMod p)⁻¹) * (y ^ k₂ * ZModI.ofZ ((k₂ : ZMod p)⁻¹)) =
        y ^ k₂ * x ^ k₁ * ZModI.ofZ ((k₂ : ZMod p)⁻¹ * (k₁ : ZMod p)⁻¹) := by
      intro k₂ _
      calc x ^ k₁ * ZModI.ofZ ((k₁ : ZMod p)⁻¹) * (y ^ k₂ * ZModI.ofZ ((k₂ : ZMod p)⁻¹))
          = y ^ k₂ * x ^ k₁ * (ZModI.ofZ ((k₂ : ZMod p)⁻¹) * ZModI.ofZ ((k₁ : ZMod p)⁻¹)) := by
              ring
        _ = y ^ k₂ * x ^ k₁ * ZModI.ofZ ((k₂ : ZMod p)⁻¹ * (k₁ : ZMod p)⁻¹) := by
              rw [← ZModI.ofZ_mul]
    have ht3 : x ^ k₁ * ZModI.ofZ ((k₁ : ZMod p)⁻¹) * (y ^ k₁ * ZModI.ofZ ((k₁ : ZMod p)⁻¹)) =
        (x * y) ^ k₁ * ZModI.ofZ (((k₁ : ZMod p) ^ 2)⁻¹) := by
      calc x ^ k₁ * ZModI.ofZ ((k₁ : ZMod p)⁻¹) * (y ^ k₁ * ZModI.ofZ ((k₁ : ZMod p)⁻¹))
          = (x * y) ^ k₁ * (ZModI.ofZ ((k₁ : ZMod p)⁻¹) * ZModI.ofZ ((k₁ : ZMod p)⁻¹)) := by
              rw [mul_pow]; ring
        _ = (x * y) ^ k₁ * ZModI.ofZ (((k₁ : ZMod p) ^ 2)⁻¹) := by
              rw [← ZModI.ofZ_mul, ← sq, inv_pow]
    rw [Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, ht3]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1; congr 1
  refine sum_Ico_sigma_bij 1 p (fun k₁ ↦ k₁ + 1) (fun _ ↦ p) 1 p (fun _ ↦ 1) (fun k₂ ↦ k₂)
    _ _ (fun k₁ k₂ ↦ (k₂, k₁)) (fun k₂ k₁ ↦ (k₁, k₂)) ?_ ?_ (fun _ _ _ _ _ _ ↦ rfl)
  · intro x y hx1 hxp hxy hyp
    exact ⟨by omega, hyp, hx1, hxy, rfl⟩
  · intro u v hu1 hup hv1 hvu
    exact ⟨hv1, by omega, by omega, hup, rfl⟩

private lemma zL11_add_eq_zSlt {p : ℕ} [Fact p.Prime] (x y y_inv : ZModI p)
    (hy : y * y_inv = 1) :
    zL11 p x y + zL11 p (x * y) y_inv = zSlt p x (x * y) := by
  dsimp [zL11, zSlt]
  have h1 : (∑ k₁ ∈ Finset.Ico 1 p, ∑ k₂ ∈ Finset.Ico 1 k₁,
        x ^ k₁ * y ^ k₂ * ZModI.ofZ ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹)) =
      ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 (p - a),
        x ^ a * (x * y) ^ b * ZModI.ofZ (((a + b : ℕ) : ZMod p)⁻¹ * (b : ZMod p)⁻¹) := by
    refine sum_Ico_sigma_bij 1 p (fun _ ↦ 1) (fun k₁ ↦ k₁) 1 p (fun _ ↦ 1) (fun a ↦ p - a)
      _ _ (fun k₁ k₂ ↦ (k₁ - k₂, k₂)) (fun a b ↦ (a + b, b)) ?_ ?_ ?_
    · intro k₁ k₂ _ hk1p hk21 hk2k1
      refine ⟨by omega, by omega, hk21, by omega, ?_⟩
      exact Prod.ext (by dsimp only; omega) rfl
    · intro a b ha1 hap hb1 hbpa
      refine ⟨by omega, by omega, hb1, by omega, ?_⟩
      exact Prod.ext (by dsimp only; omega) rfl
    · intro k₁ k₂ _ _ _ hk2k1
      have hsub : k₁ - k₂ + k₂ = k₁ := Nat.sub_add_cancel hk2k1.le
      simp only [hsub, mul_pow, ← mul_assoc, ← pow_add]
  have h2 : (∑ k₁ ∈ Finset.Ico 1 p, ∑ k₂ ∈ Finset.Ico 1 k₁,
        (x * y) ^ k₁ * y_inv ^ k₂ * ZModI.ofZ ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹)) =
      ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 (p - a),
        x ^ a * (x * y) ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * ((a + b : ℕ) : ZMod p)⁻¹) := by
    refine sum_Ico_sigma_bij 1 p (fun _ ↦ 1) (fun k₁ ↦ k₁) 1 p (fun _ ↦ 1) (fun a ↦ p - a)
      _ _ (fun k₁ k₂ ↦ (k₂, k₁ - k₂)) (fun a b ↦ (a + b, a)) ?_ ?_ ?_
    · intro k₁ k₂ _ hk1p hk21 hk2k1
      refine ⟨hk21, by omega, by omega, by omega, ?_⟩
      exact Prod.ext (by dsimp only; omega) rfl
    · intro a b ha1 hap hb1 hbpa
      refine ⟨by omega, by omega, ha1, by omega, ?_⟩
      exact Prod.ext rfl (by dsimp only; omega)
    · intro k₁ k₂ _ _ _ hk2k1
      have hsub : k₂ + (k₁ - k₂) = k₁ := Nat.add_sub_cancel' hk2k1.le
      simp only [hsub]
      have hxy : (x * y) ^ k₁ * y_inv ^ k₂ = x ^ k₂ * (x * y) ^ (k₁ - k₂) := by
        conv_lhs => rw [← hsub, pow_add, mul_pow]
        calc x ^ k₂ * y ^ k₂ * (x * y) ^ (k₁ - k₂) * y_inv ^ k₂
            = x ^ k₂ * (x * y) ^ (k₁ - k₂) * (y * y_inv) ^ k₂ := by rw [mul_pow]; ring
          _ = x ^ k₂ * (x * y) ^ (k₁ - k₂) := by rw [hy, one_pow, mul_one]
      rw [hxy, mul_comm ((k₁ : ZMod p)⁻¹)]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have ha1 := (Finset.mem_Ico.mp ha).1
  have hb1 := (Finset.mem_Ico.mp hb).1
  have hab_lt : a + b < p := by have := (Finset.mem_Ico.mp hb).2; omega
  have hp : p.Prime := Fact.out
  have hne : ∀ m : ℕ, 0 < m → m < p → (m : ZMod p) ≠ 0 := fun m hm0 hmp h0 ↦ by
    have hd := (ZMod.natCast_eq_zero_iff m p).mp h0
    have := Nat.le_of_dvd hm0 hd; omega
  have ha_ne : (a : ZMod p) ≠ 0 := hne a ha1 (by omega)
  have hb_ne : (b : ZMod p) ≠ 0 := hne b hb1 (by omega)
  have hab_ne : ((a + b : ℕ) : ZMod p) ≠ 0 := hne (a + b) (by omega) hab_lt
  have hpf : ((a + b : ℕ) : ZMod p)⁻¹ * (b : ZMod p)⁻¹ +
      (a : ZMod p)⁻¹ * ((a + b : ℕ) : ZMod p)⁻¹ = (a : ZMod p)⁻¹ * (b : ZMod p)⁻¹ := by
    have hcast : ((a + b : ℕ) : ZMod p) = (a : ZMod p) + (b : ZMod p) := by push_cast; rfl
    field_simp [ha_ne, hb_ne, hab_ne]
    rw [hcast]
  rw [← mul_add, ← ZModI.ofZ_add, hpf]

private lemma zSlt_symm {p : ℕ} [Fact p.Prime] (u u_inv v v_inv : ZModI p)
    (hu : u * u_inv = 1) (hv : v * v_inv = 1) :
    zSlt p u v + u ^ p * v ^ p * zSlt p u_inv v_inv =
      zL1 p u * zL1 p v + v ^ p * zL2 p (u * v_inv) := by
  have hprod : zL1 p u * zL1 p v =
      (∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 (p - a),
        u ^ a * v ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹)) +
      (∑ a ∈ Finset.Ico 1 p,
        u ^ a * v ^ (p - a) * ZModI.ofZ ((a : ZMod p)⁻¹ * ((p - a : ℕ) : ZMod p)⁻¹)) +
      (∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (p - a + 1) p,
        u ^ a * v ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹)) := by
    dsimp [zL1]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hrow : ∀ a ∈ Finset.Ico 1 p,
        (∑ b ∈ Finset.Ico 1 p,
          u ^ a * ZModI.ofZ ((a : ZMod p)⁻¹) * (v ^ b * ZModI.ofZ ((b : ZMod p)⁻¹))) =
        (∑ b ∈ Finset.Ico 1 (p - a),
          u ^ a * v ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹)) +
        u ^ a * v ^ (p - a) * ZModI.ofZ ((a : ZMod p)⁻¹ * ((p - a : ℕ) : ZMod p)⁻¹) +
        (∑ b ∈ Finset.Ico (p - a + 1) p,
          u ^ a * v ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹)) := by
      intro a ha
      have ha1 := (Finset.mem_Ico.mp ha).1
      have hap := (Finset.mem_Ico.mp ha).2
      have hdecomp : Finset.Ico 1 p =
          Finset.Ico 1 (p - a) ∪ insert (p - a) (Finset.Ico (p - a + 1) p) := by
        ext b; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
      have hdisj1 :
          Disjoint (Finset.Ico 1 (p - a)) (insert (p - a) (Finset.Ico (p - a + 1) p)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        simp only [Finset.mem_Ico, Finset.mem_insert] at hb1 hb2; omega
      have hdisj2 : p - a ∉ Finset.Ico (p - a + 1) p := by simp
      rw [hdecomp, Finset.sum_union hdisj1, Finset.sum_insert hdisj2]
      have hterm : ∀ b : ℕ,
          u ^ a * ZModI.ofZ ((a : ZMod p)⁻¹) * (v ^ b * ZModI.ofZ ((b : ZMod p)⁻¹)) =
          u ^ a * v ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹) := fun b ↦ by
        calc u ^ a * ZModI.ofZ ((a : ZMod p)⁻¹) * (v ^ b * ZModI.ofZ ((b : ZMod p)⁻¹))
            = u ^ a * v ^ b * (ZModI.ofZ ((a : ZMod p)⁻¹) * ZModI.ofZ ((b : ZMod p)⁻¹)) := by
                ring
          _ = u ^ a * v ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹) := by
                rw [← ZModI.ofZ_mul]
      simp_rw [hterm]; ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdiag : (∑ a ∈ Finset.Ico 1 p,
        u ^ a * v ^ (p - a) * ZModI.ofZ ((a : ZMod p)⁻¹ * ((p - a : ℕ) : ZMod p)⁻¹)) =
      -(v ^ p * zL2 p (u * v_inv)) := by
    dsimp [zL2]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hap := (Finset.mem_Ico.mp ha).2
    have hinv : ((p - a : ℕ) : ZMod p)⁻¹ = -((a : ZMod p)⁻¹) := by
      rw [Nat.cast_sub hap.le, ZMod.natCast_self, zero_sub, inv_neg]
    have hpow : v ^ p * (u * v_inv) ^ a = u ^ a * v ^ (p - a) := by
      have hvp : v ^ p = v ^ (p - a) * v ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hap.le]
      rw [hvp, mul_pow]
      calc v ^ (p - a) * v ^ a * (u ^ a * v_inv ^ a)
          = u ^ a * v ^ (p - a) * (v * v_inv) ^ a := by rw [mul_pow]; ring
        _ = u ^ a * v ^ (p - a) := by rw [hv, one_pow, mul_one]
    have hneg_ofZ : ZModI.ofZ (-(((a : ZMod p) ^ 2)⁻¹)) =
        -ZModI.ofZ (((a : ZMod p) ^ 2)⁻¹) := by ext <;> simp
    rw [hinv, mul_neg, ← sq, inv_pow, hneg_ofZ, mul_neg, ← hpow]
    ring
  have hgt : (∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (p - a + 1) p,
        u ^ a * v ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹)) =
      u ^ p * v ^ p * zSlt p u_inv v_inv := by
    dsimp [zSlt]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine sum_Ico_sigma_bij 1 p (fun a ↦ p - a + 1) (fun _ ↦ p) 1 p (fun _ ↦ 1) (fun a ↦ p - a)
      _ _ (fun a b ↦ (p - a, p - b)) (fun a b ↦ (p - a, p - b)) ?_ ?_ ?_
    · intro a b ha1 hap hba hbp
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · intro a b ha1 hap hb1 hbpa
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · intro a b _ hap _ hbp
      have hinv1 : ((p - a : ℕ) : ZMod p)⁻¹ = -((a : ZMod p)⁻¹) := by
        rw [Nat.cast_sub hap.le, ZMod.natCast_self, zero_sub, inv_neg]
      have hinv2 : ((p - b : ℕ) : ZMod p)⁻¹ = -((b : ZMod p)⁻¹) := by
        rw [Nat.cast_sub hbp.le, ZMod.natCast_self, zero_sub, inv_neg]
      have hu_pow : u ^ p * u_inv ^ (p - a) = u ^ a := by
        have hup : u ^ p = u ^ a * u ^ (p - a) := by rw [← pow_add, Nat.add_sub_cancel' hap.le]
        rw [hup]
        calc u ^ a * u ^ (p - a) * u_inv ^ (p - a)
            = u ^ a * (u * u_inv) ^ (p - a) := by rw [mul_pow]; ring
          _ = u ^ a := by rw [hu, one_pow, mul_one]
      have hv_pow : v ^ p * v_inv ^ (p - b) = v ^ b := by
        have hvp : v ^ p = v ^ b * v ^ (p - b) := by rw [← pow_add, Nat.add_sub_cancel' hbp.le]
        rw [hvp]
        calc v ^ b * v ^ (p - b) * v_inv ^ (p - b)
            = v ^ b * (v * v_inv) ^ (p - b) := by rw [mul_pow]; ring
          _ = v ^ b := by rw [hv, one_pow, mul_one]
      simp only [hinv1, hinv2, neg_mul_neg]
      calc u ^ a * v ^ b * ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹)
          = (u ^ p * u_inv ^ (p - a)) * (v ^ p * v_inv ^ (p - b)) *
              ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹) := by rw [hu_pow, hv_pow]
        _ = u ^ p * v ^ p * (u_inv ^ (p - a) * v_inv ^ (p - b) *
              ZModI.ofZ ((a : ZMod p)⁻¹ * (b : ZMod p)⁻¹)) := by ring
  rw [hprod, hdiag, hgt]
  dsimp [zSlt]
  ring

private lemma zL11_neg_one_I_reversal {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    zL11 p (-1) (ZModI.I p) =
      -ZModI.ofZ ((-1 : ZMod p) ^ ((p - 1) / 2)) * ZModI.I p * zL11 p (-ZModI.I p) (-1) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set N : ℕ := (p - 1) / 2
  have hnegp : (-1 : ZModI p) ^ p = -1 := Odd.neg_one_pow ⟨N, by omega⟩
  have hIp : (ZModI.I p) ^ p = ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p := by
    rw [ZModI.I_pow_cases, ite_eq_right (by omega), show p / 2 = N by omega]
  dsimp [zL11]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine sum_Ico_sigma_bij 1 p (fun _ ↦ 1) (fun k₁ ↦ k₁) 1 p (fun _ ↦ 1) (fun k₁ ↦ k₁)
    _ _ (fun k₁ k₂ ↦ (p - k₂, p - k₁)) (fun k₁ k₂ ↦ (p - k₂, p - k₁)) ?_ ?_ ?_
  · intro k₁ k₂ _ hk1p hk21 hk2k1
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · intro q₁ q₂ _ hq1p hq21 hq2q1
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · intro k₁ k₂ _ hk1p _ hk2k1
    have ht2p : k₂ < p := by omega
    have hinv1 : ((p - k₁ : ℕ) : ZMod p)⁻¹ = -((k₁ : ZMod p)⁻¹) := by
      rw [Nat.cast_sub hk1p.le, ZMod.natCast_self, zero_sub, inv_neg]
    have hinv2 : ((p - k₂ : ℕ) : ZMod p)⁻¹ = -((k₂ : ZMod p)⁻¹) := by
      rw [Nat.cast_sub ht2p.le, ZMod.natCast_self, zero_sub, inv_neg]
    have hneg_pow : (-1 : ZModI p) ^ p * (-1 : ZModI p) ^ (p - k₁) = (-1 : ZModI p) ^ k₁ := by
      rw [← pow_add, show p + (p - k₁) = k₁ + 2 * (p - k₁) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    have hI_pow : (ZModI.I p) ^ p * (-ZModI.I p) ^ (p - k₂) = (ZModI.I p) ^ k₂ := by
      have hmi : ZModI.I p * (-ZModI.I p) = 1 := by rw [mul_neg, ZModI.I_sq, neg_neg]
      have hIp_split : (ZModI.I p) ^ p = (ZModI.I p) ^ k₂ * (ZModI.I p) ^ (p - k₂) := by
        rw [← pow_add, Nat.add_sub_cancel' ht2p.le]
      rw [hIp_split]
      calc (ZModI.I p) ^ k₂ * (ZModI.I p) ^ (p - k₂) * (-ZModI.I p) ^ (p - k₂)
          = (ZModI.I p) ^ k₂ * (ZModI.I p * (-ZModI.I p)) ^ (p - k₂) := by rw [mul_pow]; ring
        _ = (ZModI.I p) ^ k₂ := by rw [hmi, one_pow, mul_one]
    simp only [hinv1, hinv2, neg_mul_neg]
    calc (-1 : ZModI p) ^ k₁ * (ZModI.I p) ^ k₂ *
            ZModI.ofZ ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹)
        = ((-1 : ZModI p) ^ p * (-1 : ZModI p) ^ (p - k₁)) *
            ((ZModI.I p) ^ p * (-ZModI.I p) ^ (p - k₂)) *
            ZModI.ofZ ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹) := by rw [hneg_pow, hI_pow]
      _ = (-1 : ZModI p) ^ p * (ZModI.I p) ^ p *
            ((-ZModI.I p) ^ (p - k₂) * (-1 : ZModI p) ^ (p - k₁) *
              ZModI.ofZ ((k₂ : ZMod p)⁻¹ * (k₁ : ZMod p)⁻¹)) := by
            rw [mul_comm ((k₂ : ZMod p)⁻¹)]; ring
      _ = -ZModI.ofZ ((-1 : ZMod p) ^ N) * ZModI.I p *
            ((-ZModI.I p) ^ (p - k₂) * (-1 : ZModI p) ^ (p - k₁) *
              ZModI.ofZ ((k₂ : ZMod p)⁻¹ * (k₁ : ZMod p)⁻¹)) := by
            rw [hnegp, hIp]; ring

private lemma two_mul_descTruncatedAltT_one_neg_one_eq_im {p : ℕ} [Fact p.Prime] :
    (2 : ZMod p) * descTruncatedAltT (ZMod p) p [.pos 1, .neg 1] =
      (zL11 p 1 (ZModI.I p) + zL11 p (-1) (ZModI.I p)).im := by
  have hsum_L11 : (zL11 p 1 (ZModI.I p) + zL11 p (-1) (ZModI.I p)).im =
      ∑ k₁ ∈ Finset.Ico 1 p, ∑ k₂ ∈ Finset.Ico 1 k₁,
        (if k₁ % 2 = 0 ∧ k₂ % 2 = 1 then
          (2 : ZMod p) * (-1 : ZMod p) ^ ((k₂ - 1) / 2) *
            ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹)
         else 0) := by
    rw [ZModI.add_im]
    dsimp [zL11]
    rw [ZModI.sum_im, ZModI.sum_im, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [ZModI.sum_im, ZModI.sum_im, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hpow_neg1 : ∀ m : ℕ, (-1 : ZModI p) ^ m = ZModI.ofZ ((-1 : ZMod p) ^ m) := by
      intro m; induction m with
      | zero => ext <;> simp
      | succ m ih => rw [pow_succ, pow_succ, ih]; ext <;> simp
    rw [one_pow, one_mul, hpow_neg1 k₁, ZModI.I_pow_cases]
    rcases Nat.even_or_odd k₁ with ⟨r₁, rfl⟩ | ⟨r₁, rfl⟩
    · have hk1_ev : (r₁ + r₁) % 2 = 0 := by omega
      rcases Nat.even_or_odd k₂ with ⟨r₂, rfl⟩ | ⟨r₂, rfl⟩
      · have hk2_ev : (r₂ + r₂) % 2 = 0 := by omega
        simp [hk2_ev]
      · have hk2_odd : (2 * r₂ + 1) % 2 = 1 := by omega
        have hk2_div : (2 * r₂ + 1) / 2 = r₂ := by omega
        have hk1_neg1 : (-1 : ZMod p) ^ (r₁ + r₁) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        simp [hk1_ev, hk2_odd, hk2_div, hk1_neg1]
        ring
    · rcases Nat.even_or_odd k₂ with ⟨r₂, rfl⟩ | ⟨r₂, rfl⟩
      · have hk2_ev : (r₂ + r₂) % 2 = 0 := by omega
        simp [hk2_ev]
      · have hk2_ne : (2 * r₂ + 1) % 2 = 1 := by omega
        have hk1_neg1 : (-1 : ZMod p) ^ (2 * r₁ + 1) = -1 := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        simp [hk2_ne, hk1_neg1]
  rw [hsum_L11, descTruncatedAltT_def, Finset.mul_sum]
  let T : Finset (DescBoundedTuple p ([SignedIndex.pos 1, SignedIndex.neg 1]).length) :=
    Finset.univ.filter (fun n ↦ IsMultipleTParity n.1)
  let S : Finset (Σ k₁ : ℕ, ℕ) :=
    ((Finset.Ico 1 p).sigma fun k₁ ↦ Finset.Ico 1 k₁).filter
      (fun t ↦ t.1 % 2 = 0 ∧ t.2 % 2 = 1)
  have h1 : (∑ k₁ ∈ Finset.Ico 1 p, ∑ k₂ ∈ Finset.Ico 1 k₁,
        (if k₁ % 2 = 0 ∧ k₂ % 2 = 1 then
          (2 : ZMod p) * (-1 : ZMod p) ^ ((k₂ - 1) / 2) *
            ((k₁ : ZMod p)⁻¹ * (k₂ : ZMod p)⁻¹)
         else 0)) =
      ∑ t ∈ S, (2 : ZMod p) * (-1 : ZMod p) ^ ((t.2 - 1) / 2) *
        ((t.1 : ZMod p)⁻¹ * (t.2 : ZMod p)⁻¹) := by
    rw [Finset.sum_sigma', ← Finset.sum_filter]
  rw [h1]
  let e : ↥T ≃ ↥S :=
    { toFun := fun n ↦ ⟨⟨n.1.1 ⟨0, by decide⟩, n.1.1 ⟨1, by decide⟩⟩, by
        have hn_par := (Finset.mem_filter.mp n.2).2
        have hp0 := hn_par ⟨0, by decide⟩
        have hp1 := hn_par ⟨1, by decide⟩
        have hb0 := n.1.2.2 ⟨0, by decide⟩
        have hb1 := n.1.2.2 ⟨1, by decide⟩
        have hlt := n.1.2.1 (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
        simp only [List.length_cons, List.length_nil] at hp0 hp1
        exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
          ⟨Finset.mem_Ico.mpr ⟨hb0.1, hb0.2⟩, Finset.mem_Ico.mpr ⟨hb1.1, hlt⟩⟩,
          ⟨by simpa using hp0, by simpa using hp1⟩⟩⟩
      invFun := fun t ↦
        ⟨⟨fun j ↦ if j.1 = 0 then t.1.1 else t.1.2,
          fun i j hij ↦ by
            have hi : i.1 < 2 := by have := i.2; simp at this; omega
            have hj : j.1 < 2 := by have := j.2; simp at this; omega
            have ht := Finset.mem_Ico.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp t.2).1).2
            dsimp only
            rw [ite_eq_left (by omega : i.1 = 0), ite_eq_right (by omega : j.1 ≠ 0)]
            exact ht.2,
          fun j ↦ by
            have hj : j.1 < 2 := by have := j.2; simp at this; omega
            have ht1 := Finset.mem_Ico.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp t.2).1).1
            have ht2 := Finset.mem_Ico.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp t.2).1).2
            dsimp only
            split_ifs <;> omega⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
           have hj : j.1 < 2 := by have := j.2; simp at this; omega
           have hpar := (Finset.mem_filter.mp t.2).2
           dsimp only [IsMultipleTParity_def, List.length_cons, List.length_nil]
           split_ifs <;> omega⟩⟩
      left_inv := fun n ↦ by
        apply Subtype.ext; apply Subtype.ext; funext j
        have hj : j.1 < 2 := by have := j.2; simp at this; omega
        by_cases hj0 : j.1 = 0
        · have hjeq : j = ⟨0, by decide⟩ := Fin.ext hj0
          subst hjeq; rfl
        · have hj1 : j.1 = 1 := by omega
          have hjeq : j = ⟨1, by decide⟩ := Fin.ext hj1
          subst hjeq; rfl
      right_inv := fun t ↦ by ext <;> rfl }
  rw [← Finset.sum_coe_sort T, ← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv e _ _ fun n ↦ ?_
  have huniv :
      (Finset.univ :
          Finset (Fin ([SignedIndex.pos 1, SignedIndex.neg 1] : List SignedIndex).length)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
    have hj : j.1 < 2 := j.2
    omega
  rw [huniv, Finset.prod_pair (by decide)]
  change (2 : ZMod p) *
      (((signedIndexRingSign (ZMod p) (.pos 1)) ^ ((n.1.1 ⟨0, by decide⟩ - 2) / 2) /
        (n.1.1 ⟨0, by decide⟩ : ZMod p) ^ 1) *
       ((signedIndexRingSign (ZMod p) (.neg 1)) ^ ((n.1.1 ⟨1, by decide⟩ - 1) / 2) /
        (n.1.1 ⟨1, by decide⟩ : ZMod p) ^ 1)) =
    (2 : ZMod p) * (-1 : ZMod p) ^ ((n.1.1 ⟨1, by decide⟩ - 1) / 2) *
      ((n.1.1 ⟨0, by decide⟩ : ZMod p)⁻¹ * (n.1.1 ⟨1, by decide⟩ : ZMod p)⁻¹)
  rw [signedIndexRingSign_def, signedIndexRingSign_def]
  dsimp only
  rw [one_pow, pow_one, pow_one, one_div, div_eq_mul_inv]
  ring

private lemma descTruncatedAltT_neg_two_eq_zL2_im {p : ℕ} [Fact p.Prime] :
    descTruncatedAltT (ZMod p) p [.neg 2] = (zL2 p (ZModI.I p)).im := by
  dsimp [zL2]
  rw [ZModI.sum_im, descTruncatedAltT_def]
  let T : Finset (DescBoundedTuple p ([SignedIndex.neg 2]).length) :=
    Finset.univ.filter (fun n ↦ IsMultipleTParity n.1)
  let S : Finset ℕ := (Finset.Ico 1 p).filter (fun k ↦ k % 2 = 1)
  have h1 : (∑ k ∈ Finset.Ico 1 p,
        ((ZModI.I p) ^ k * ZModI.ofZ (((k : ZMod p) ^ 2)⁻¹)).im) =
      ∑ k ∈ S, (-1 : ZMod p) ^ ((k - 1) / 2) * ((k : ZMod p) ^ 2)⁻¹ := by
    have hsplit : (∑ k ∈ Finset.Ico 1 p,
          ((ZModI.I p) ^ k * ZModI.ofZ (((k : ZMod p) ^ 2)⁻¹)).im) =
        ∑ k ∈ Finset.Ico 1 p,
          if k % 2 = 1 then (-1 : ZMod p) ^ ((k - 1) / 2) * ((k : ZMod p) ^ 2)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ZModI.I_pow_cases]
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp [show (r + r) % 2 = 0 by omega]
      · simp [show (2 * r + 1) % 2 = 1 by omega, show (2 * r + 1) / 2 = r by omega]
    rw [hsplit, ← Finset.sum_filter]
  rw [h1]
  let e : ↥T ≃ ↥S :=
    { toFun := fun n ↦ ⟨n.1.1 0, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr (n.1.2.2 0),
          by simpa [IsMultipleTParity_def] using (Finset.mem_filter.mp n.2).2 0⟩⟩
      invFun := fun k ↦
        ⟨⟨fun _ ↦ k.1, fun i j hij ↦ by
            have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
            have hj : j.1 = 0 := Nat.lt_one_iff.mp j.2
            exact absurd (Fin.ext (hi.trans hj.symm)) hij.ne,
          fun _ ↦ Finset.mem_Ico.mp (Finset.mem_filter.mp k.2).1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
           have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
           subst hj0
           simpa [IsMultipleTParity_def] using (Finset.mem_filter.mp k.2).2⟩⟩
      left_inv := fun n ↦ by
        apply Subtype.ext; apply Subtype.ext; funext j
        have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
        subst hj0; rfl
      right_inv := fun k ↦ Subtype.ext rfl }
  rw [← Finset.sum_coe_sort T, ← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv e _ _ fun n ↦ ?_
  have huniv :
      (Finset.univ : Finset (Fin ([SignedIndex.neg 2] : List SignedIndex).length)) = {0} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp j.2)
  rw [huniv, Finset.prod_singleton]
  change (signedIndexRingSign (ZMod p) (.neg 2)) ^ ((n.1.1 0 - 1) / 2) /
      (n.1.1 0 : ZMod p) ^ 2 =
    (-1 : ZMod p) ^ ((n.1.1 0 - 1) / 2) * ((n.1.1 0 : ZMod p) ^ 2)⁻¹
  rw [signedIndexRingSign_def, div_eq_mul_inv]

private lemma descTruncatedAltT_one_neg_one_eq (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    have : Fact p.Prime := ⟨hp⟩
    (2 : ZMod p) * descTruncatedAltT (ZMod p) p [.pos 1, .neg 1] =
      -descTruncatedAltT (ZMod p) p [.neg 2] := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) = 2 * 2 := by ring
    rw [h4]; exact mul_ne_zero h2ne h2ne
  set N : ℕ := (p - 1) / 2
  set eps : ZMod p := (-1 : ZMod p) ^ N
  have heps2 : eps ^ 2 = 1 := by
    dsimp [eps]; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hIp : (ZModI.I p) ^ p = ZModI.ofZ eps * ZModI.I p := by
    rw [ZModI.I_pow_cases, ite_eq_right (by omega), show p / 2 = N by omega]
  have hmIp : (-ZModI.I p) ^ p = -ZModI.ofZ eps * ZModI.I p := by
    rw [Odd.neg_pow ⟨N, by omega⟩, hIp]; ring
  have hIp_sq : (ZModI.I p) ^ p * (ZModI.I p) ^ p = -1 := by
    rw [hIp]
    calc ZModI.ofZ eps * ZModI.I p * (ZModI.ofZ eps * ZModI.I p)
        = (ZModI.ofZ eps * ZModI.ofZ eps) * (ZModI.I p * ZModI.I p) := by ring
      _ = ZModI.ofZ (eps ^ 2) * (ZModI.I p * ZModI.I p) := by rw [← ZModI.ofZ_mul, sq]
      _ = -1 := by rw [heps2, ZModI.I_sq]; ext <;> simp
  have hI_mI_p : (ZModI.I p) ^ p * (-ZModI.I p) ^ p = 1 := by
    rw [hIp, hmIp]
    calc ZModI.ofZ eps * ZModI.I p * (-ZModI.ofZ eps * ZModI.I p)
        = -((ZModI.ofZ eps * ZModI.ofZ eps) * (ZModI.I p * ZModI.I p)) := by ring
      _ = -(ZModI.ofZ (eps ^ 2) * (ZModI.I p * ZModI.I p)) := by rw [← ZModI.ofZ_mul, sq]
      _ = 1 := by rw [heps2, ZModI.I_sq]; ext <;> simp
  -- Step 1: Im(zL11(i, 1))
  have hA1 := zL11_add_eq_zSlt (p := p) (ZModI.I p) 1 1 (mul_one _)
  rw [mul_one, ← two_mul] at hA1
  have hB1 := zSlt_symm (p := p) (ZModI.I p) (-ZModI.I p) (ZModI.I p) (-ZModI.I p)
    (by rw [mul_neg, ZModI.I_sq, neg_neg]) (by rw [mul_neg, ZModI.I_sq, neg_neg])
  rw [hIp_sq, neg_one_mul, ← ZModI.conj_I, ← zSlt_conj,
    show ZModI.I p * (ZModI.I p).conj = 1 by rw [ZModI.conj_I, mul_neg, ZModI.I_sq, neg_neg],
    zL2_one_eq_zero hp3, mul_zero, add_zero] at hB1
  have hSlt_ii : (zSlt p (ZModI.I p) (ZModI.I p) + -(zSlt p (ZModI.I p) (ZModI.I p)).conj).im =
      (2 : ZMod p) * (zSlt p (ZModI.I p) (ZModI.I p)).im := by
    simp only [ZModI.add_im, ZModI.neg_im, ZModI.conj_im]; ring
  have hL1_sq_im : (zL1 p (ZModI.I p) * zL1 p (ZModI.I p)).im =
      (2 : ZMod p) * (zL1 p (ZModI.I p)).re * (zL1 p (ZModI.I p)).im := by
    simp only [ZModI.mul_im]; ring
  have him_i1 : (4 : ZMod p) * (zL11 p (ZModI.I p) 1).im =
      (2 : ZMod p) * (zL1 p (ZModI.I p)).re * (zL1 p (ZModI.I p)).im := by
    have himA := congrArg ZModI.im hA1
    have himB := congrArg ZModI.im hB1
    rw [hSlt_ii, hL1_sq_im] at himB
    rw [two_mul, ZModI.add_im, ← two_mul] at himA
    linear_combination 2 * himA + himB
  -- Step 2: Im(zL11(1, i)) via stuffle L1(1)*L1(i) = 0
  have hst1 := zL1_mul_zL1 (p := p) 1 (ZModI.I p)
  rw [zL1_one_eq_zero (by omega), zero_mul, one_mul] at hst1
  have him_1i : (4 : ZMod p) * (zL11 p 1 (ZModI.I p)).im =
      -(4 : ZMod p) * (zL2 p (ZModI.I p)).im -
        (2 : ZMod p) * (zL1 p (ZModI.I p)).re * (zL1 p (ZModI.I p)).im := by
    have him := congrArg ZModI.im hst1
    simp only [ZModI.zero_im, ZModI.add_im] at him
    linear_combination -4 * him - him_i1
  -- Step 3: Re(zL11(i, -1))
  have hmI_eq : -ZModI.I p = (ZModI.I p).conj := (ZModI.conj_I p).symm
  have hm1_eq : (-1 : ZModI p) = (-1 : ZModI p).conj := by ext <;> simp
  have hI_eq : ZModI.I p = (-ZModI.I p).conj := by ext <;> simp
  have hA2 := zL11_add_eq_zSlt (p := p) (ZModI.I p) (-1) (-1) (by simp)
  rw [mul_neg_one, hmI_eq] at hA2
  nth_rw 2 [hm1_eq] at hA2
  rw [← zL11_conj, ← hmI_eq] at hA2
  have hB2 := zSlt_symm (p := p) (ZModI.I p) (-ZModI.I p) (-ZModI.I p) (ZModI.I p)
    (by rw [mul_neg, ZModI.I_sq, neg_neg]) (by rw [neg_mul, ZModI.I_sq, neg_neg])
  rw [hI_mI_p, one_mul, ZModI.I_sq, zL2_neg_one_eq_zero hp3, mul_zero, add_zero] at hB2
  nth_rw 2 [hmI_eq] at hB2
  rw [hI_eq, ← zSlt_conj, ← hI_eq, hmI_eq, ← zL1_conj, ← hmI_eq] at hB2
  have hre_im1 : (4 : ZMod p) * (zL11 p (ZModI.I p) (-1)).re =
      (zL1 p (ZModI.I p)).re ^ 2 + (zL1 p (ZModI.I p)).im ^ 2 := by
    have hreA := congrArg ZModI.re hA2
    have hreB := congrArg ZModI.re hB2
    simp only [ZModI.add_re, ZModI.conj_re, ZModI.mul_re, ZModI.conj_im] at hreA hreB
    linear_combination 2 * hreA + hreB
  have hpref_im : ∀ z : ZModI p, (-ZModI.ofZ eps * ZModI.I p * z).im = -eps * z.re := by
    intro z
    simp only [ZModI.mul_im, ZModI.mul_re, ZModI.neg_re, ZModI.neg_im, ZModI.ofZ_re,
      ZModI.ofZ_im, ZModI.I_re, ZModI.I_im]
    ring
  have hpref_re : ∀ z : ZModI p, (-ZModI.ofZ eps * ZModI.I p * z).re = eps * z.im := by
    intro z
    simp only [ZModI.mul_re, ZModI.mul_im, ZModI.neg_re, ZModI.neg_im, ZModI.ofZ_re,
      ZModI.ofZ_im, ZModI.I_re, ZModI.I_im]
    ring
  -- Step 4: Im(zL11(-1, i)) via reversal
  have hrev := zL11_neg_one_I_reversal (p := p) hp3
  rw [hmI_eq] at hrev
  nth_rw 2 [hm1_eq] at hrev
  rw [← zL11_conj] at hrev
  change _ = -ZModI.ofZ eps * ZModI.I p * _ at hrev
  have him_m1i : (4 : ZMod p) * (zL11 p (-1) (ZModI.I p)).im =
      -eps * ((zL1 p (ZModI.I p)).re ^ 2 + (zL1 p (ZModI.I p)).im ^ 2) := by
    have him := congrArg ZModI.im hrev
    rw [hpref_im, ZModI.conj_re] at him
    linear_combination 4 * him - eps * hre_im1
  -- Step 5: Combine using symm relation re = -eps * im
  have hL1sym := zL1_I_symm (p := p) hp3
  rw [hmI_eq, ← zL1_conj] at hL1sym
  change _ = -ZModI.ofZ eps * ZModI.I p * _ at hL1sym
  have hre_eq : (zL1 p (ZModI.I p)).re = -eps * (zL1 p (ZModI.I p)).im := by
    have hre := congrArg ZModI.re hL1sym
    rw [hpref_re, ZModI.conj_im, mul_neg, ← neg_mul] at hre
    exact hre
  have h4sum : (4 : ZMod p) * (zL11 p 1 (ZModI.I p) + zL11 p (-1) (ZModI.I p)).im =
      -(4 : ZMod p) * (zL2 p (ZModI.I p)).im := by
    rw [ZModI.add_im, mul_add, him_1i, him_m1i, hre_eq]
    have h1 : (1 : ZMod p) - eps ^ 2 = 0 := sub_eq_zero.mpr heps2.symm
    calc -(4 : ZMod p) * (zL2 p (ZModI.I p)).im -
          2 * (-eps * (zL1 p (ZModI.I p)).im) * (zL1 p (ZModI.I p)).im +
          -eps * ((-eps * (zL1 p (ZModI.I p)).im) ^ 2 + (zL1 p (ZModI.I p)).im ^ 2)
        = -(4 : ZMod p) * (zL2 p (ZModI.I p)).im +
            eps * (1 - eps ^ 2) * (zL1 p (ZModI.I p)).im ^ 2 := by ring
      _ = -(4 : ZMod p) * (zL2 p (ZModI.I p)).im := by rw [h1]; ring
  have hsum_im : (zL11 p 1 (ZModI.I p) + zL11 p (-1) (ZModI.I p)).im =
      -(zL2 p (ZModI.I p)).im := by
    apply mul_left_cancel₀ h4ne
    linear_combination h4sum
  rw [two_mul_descTruncatedAltT_one_neg_one_eq_im, descTruncatedAltT_neg_two_eq_zL2_im, hsum_im]

/-- Relation between $T_{\mathcal{A}}(1, \overline{1})$ and the finite Catalan constant
$G_{\mathcal{A}} = T_{\mathcal{A}}(\overline{2})$ (Proposition 4.5, `main.tex` line 1056):
$$T_{\mathcal{A}}(1, \overline{1}) = -\frac{1}{2} G_{\mathcal{A}}.$$ -/
theorem finiteAltMultipleT_one_neg_one :
    finiteAltMultipleT [.pos 1, .neg 1] = -(1 / 2 : ℚ) • finiteCatalan := by
  rw [← finiteAltMultipleT_singleton_neg_two]
  have h2 : (2 : ℚ) • finiteAltMultipleT [.pos 1, .neg 1] =
      -finiteAltMultipleT [.neg 2] := by
    rw [finiteAltMultipleT_def, finiteAltMultipleT_def, rat_smul_mkKanekoZagier,
      ← map_neg]
    refine mkKanekoZagier_eq_of_forall_gt 3 fun p hp3 ↦ ?_
    rcases p with ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    dsimp only at hp3 ⊢
    change (((2 : ℚ) : ZMod p) * descTruncatedAltT (ZMod p) p [.pos 1, .neg 1]) =
      -descTruncatedAltT (ZMod p) p [.neg 2]
    rw [show (((2 : ℚ) : ZMod p)) = (2 : ZMod p) by norm_cast]
    exact descTruncatedAltT_one_neg_one_eq p hp hp3
  have hmul := congrArg ((1 / 2 : ℚ) • ·) h2
  rw [smul_smul, smul_neg, ← neg_smul] at hmul
  norm_num at hmul
  simpa [neg_smul] using hmul

/-- Generating set of $\mathsf{FAMTV}_2$ (Proposition 4.5, `main.tex` line 1042):
$$\mathsf{FAMTV}_2 = \langle G_{\mathcal{A}}, (-1)^{p'} G_{\mathcal{A}} \rangle.$$ -/
theorem famtvSubspace_two_eq_span :
    famtvSubspace 2 =
      Submodule.span ℚ
        ({finiteCatalan, negOneHalfPrime * finiteCatalan} : Set KanekoZagierRing) := by
  rw [famtvSubspace_def]
  apply le_antisymm
  · refine Submodule.span_le.mpr fun x hx ↦ ?_
    rcases hx with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩, hw, rfl⟩
    · simp at hw
    · rw [SignedIndex.weight_cons, SignedIndex.weight_nil, add_zero] at hw
      cases a with
      | pos n =>
        rw [SignedIndex.pos_abs] at hw; have hn2 : n = 2 := Subtype.ext hw; subst hn2
        rw [finiteAltMultipleT_singleton_pos_two]; exact Submodule.zero_mem _
      | neg n =>
        rw [SignedIndex.neg_abs] at hw; have hn2 : n = 2 := Subtype.ext hw; subst hn2
        rw [finiteAltMultipleT_singleton_neg_two]; exact Submodule.subset_span (by simp)
    · simp only [SignedIndex.weight_cons, SignedIndex.weight_nil, add_zero] at hw
      have ha1 := SignedIndex.one_le_abs a
      have hb1 := SignedIndex.one_le_abs b
      have hab1 : (a.abs : ℕ) = 1 ∧ (b.abs : ℕ) = 1 := by omega
      have ha_cases : a = .pos 1 ∨ a = .neg 1 := by
        cases a with
        | pos n => left; exact congrArg SignedIndex.pos (Subtype.ext hab1.1)
        | neg n => right; exact congrArg SignedIndex.neg (Subtype.ext hab1.1)
      have hb_cases : b = .pos 1 ∨ b = .neg 1 := by
        cases b with
        | pos n => left; exact congrArg SignedIndex.pos (Subtype.ext hab1.2)
        | neg n => right; exact congrArg SignedIndex.neg (Subtype.ext hab1.2)
      rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
      · rw [finiteAltMultipleT_pos_one_pos_one]; exact Submodule.zero_mem _
      · rw [finiteAltMultipleT_one_neg_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [finiteAltMultipleT_neg_one_one_eq, finiteAltMultipleT_one_neg_one]
        have hrew : -negOneHalfPrime * (-(1 / 2 : ℚ) • finiteCatalan) =
            (1 / 2 : ℚ) • (negOneHalfPrime * finiteCatalan) := by
          rw [neg_mul, neg_smul, mul_neg, neg_neg, mul_smul_comm]
        rw [hrew]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · have hsh := two_mul_finiteAltMultipleT_one_neg_one_add_neg_one_neg_one
        have heq : finiteAltMultipleT [.neg 1, .neg 1] = finiteCatalan := by
          have h1 : finiteAltMultipleT [.neg 1, .neg 1] =
              -(2 : ℚ) • finiteAltMultipleT [.pos 1, .neg 1] := by
            rw [neg_smul, ← add_eq_zero_iff_eq_neg, add_comm]
            exact hsh
          rw [h1, finiteAltMultipleT_one_neg_one, neg_smul, neg_smul, smul_neg, neg_neg,
            smul_smul]
          norm_num
        rw [heq]
        exact Submodule.subset_span (by simp)
    · simp only [SignedIndex.weight_cons] at hw
      have ha1 := SignedIndex.one_le_abs a
      have hb1 := SignedIndex.one_le_abs b
      have hc1 := SignedIndex.one_le_abs c
      omega
  · refine Submodule.span_le.mpr fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine Submodule.subset_span ⟨[.neg 2], ?_, finiteAltMultipleT_singleton_neg_two⟩
      rw [SignedIndex.weight_cons, SignedIndex.weight_nil]; rfl
    · have hmem : finiteAltMultipleT [.neg 1, .pos 1] ∈
          Submodule.span ℚ {x : KanekoZagierRing |
            ∃ s : List SignedIndex, SignedIndex.weight s = 2 ∧ finiteAltMultipleT s = x} := by
        refine Submodule.subset_span ⟨[.neg 1, .pos 1], ?_, rfl⟩
        rw [SignedIndex.weight_cons, SignedIndex.weight_cons, SignedIndex.weight_nil]; rfl
      have hsmul := Submodule.smul_mem _ (2 : ℚ) hmem
      rw [finiteAltMultipleT_neg_one_one_eq, finiteAltMultipleT_one_neg_one, neg_mul, neg_smul,
        mul_neg, neg_neg, mul_smul_comm, smul_smul] at hsmul
      norm_num at hsmul
      exact hsmul

end FAMTVSpaceWeightTwo

end Papers.arxiv_2403_18075

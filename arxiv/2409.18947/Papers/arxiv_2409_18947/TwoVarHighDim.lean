module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18947.TwoVar

/-!
# Remark 4.3, Three-Generator and `n`-Generator Two-Variable Skew PBW Extensions (Section 4)

Formalizes Remark 4.3 and Sections 4.2–4.3 of Andrés Rubiano and Armando
Reyes, *Smooth geometry of skew PBW extensions over commutative polynomial rings I*
(`arXiv:2409.18947v1`):

- `twoVar_secondType_const_of_twistedDeriv` (Remark 4.3, `L1993–2034`): a
  triangular twist `x_i t₂ = (t₂ + h(t₁)) x_i + p₁(t₁, t₂)` (`h ∈ k[t₁]`) admitting a twisted
  `t₁`-derivation forces `h` to be constant (`[CharZero k]`).
- `TwoVarNRepairedConds`: the repaired conditions `(4.56)–(4.63)` (`s ≠ i, j` in `(4.59)`,
  `k ≠ s, i, j` in `(4.62)`, and `q_{s,k}^{(s)}` in the `k > s` sum of `(4.63)`).
- `twoVarNuTConds_of_isTwoVarSkewPBW` and `twoVar_p_b_eq_of_isTwoVarSkewPBW`: associativity of
  `IsTwoVarSkewPBW` automatically forces `TwoVarNuTConds` and `p_i (b_{i,0} - b_{i,1}) = 0`.
- `twoVar3_auto_and_comm` (Proposition 4.4),
  `twoVar3_isDifferentiallySmooth` (Theorem 4.5),
  `twoVarN_auto_and_comm` (Proposition 4.6), and
  `twoVarN_isDifferentiallySmooth` (Theorem 4.7).

## Formalization Notes

See `Papers.arxiv_2409_18947.ErrataHighDim` and `Papers/arxiv_2409_18947/README.md` for
counterexamples to the unpatched statements of Propositions 4.4 and 4.6 and the proof steps of
Theorems 4.5 and 4.7.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus MvPolynomial SkewPBW

section Remark43

private lemma finsupp_finset_sum_apply_tvhd {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ c ∈ s, f c) a = ∑ c ∈ s, f c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Finsupp.add_apply, ih]

private lemma mvPoly_mul_var_eq_tvhd {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (f0 : MvPolynomial (Fin 2) k) (f1 : Fin n → MvPolynomial (Fin 2) k)
    (heq : ι f0 + ∑ r : Fin n, ι (f1 r) * x r = 0) :
    f0 = 0 ∧ ∀ r : Fin n, f1 r = 0 := by
  have hcoord := congrArg h.coords heq
  have hι0 : h.coords (ι f0) = Finsupp.single 0 f0 := h.coords_ι f0
  have hι1 : ∀ r : Fin n,
      h.coords (ι (f1 r) * x r) = Finsupp.single (Finsupp.single r 1) (f1 r) := fun r ↦ by
    rw [← monomial_single_one x r]; exact h.coords_ι_mul_monomial (f1 r) _
  rw [h.coords_add, h.coords_finset_sum, h.coords_zero, hι0] at hcoord
  simp_rw [hι1] at hcoord
  have hne : ∀ r : Fin n, (Finsupp.single r 1 : Fin n →₀ ℕ) ≠ 0 := fun r h0 ↦ by
    have hr := congrArg (fun f : Fin n →₀ ℕ ↦ f r) h0; simp at hr
  have hf0 : f0 = 0 := by
    have h0 := congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g 0) hcoord
    rw [Finsupp.add_apply, finsupp_finset_sum_apply_tvhd, Finsupp.zero_apply] at h0
    simpa [hne] using h0
  refine ⟨hf0, fun r ↦ ?_⟩
  have hr :=
    congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g (Finsupp.single r 1)) hcoord
  have hs : ∀ m : Fin n, (Finsupp.single m 1 : Fin n →₀ ℕ) = Finsupp.single r 1 ↔ m = r := fun m ↦
    ⟨fun hm ↦ by by_contra hmr; have := congrArg (fun f ↦ f m) hm; simp [hmr] at this,
      fun hm ↦ hm ▸ rfl⟩
  rw [Finsupp.add_apply, finsupp_finset_sum_apply_tvhd, Finsupp.zero_apply] at hr
  simpa [(hne r).symm, Finsupp.single_apply, hs] using hr

private lemma mvPoly_mul_var_deg2_eq_tvhd {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) {i j : Fin n} (hij : i < j)
    (fc f0 : MvPolynomial (Fin 2) k) (fr : Fin n → MvPolynomial (Fin 2) k)
    (heq : ι fc * (x i * x j) + ι f0 + ∑ r : Fin n, ι (fr r) * x r = 0) :
    fc = 0 ∧ f0 = 0 ∧ ∀ r : Fin n, fr r = 0 := by
  let α2 : Fin n →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  have hle : ∀ m : Fin n, (Finsupp.single j 1 : Fin n →₀ ℕ) m ≠ 0 → i ≤ m := fun m hm ↦ by
    have hmj : m = j := by by_contra hne; simp [hne] at hm
    exact hmj ▸ hij.le
  have hxij : x i * x j = monomial x α2 := by
    rw [← monomial_single_one x j, mul_monomial_of_le x hle]
  have hdeg2 : α2.degree = 2 := by simp [α2, map_add]
  have hne20 : α2 ≠ 0 := fun h0 ↦ by simp [h0] at hdeg2
  have hne21 : ∀ r : Fin n, α2 ≠ Finsupp.single r 1 := fun r h0 ↦ by
    have hd := congrArg Finsupp.degree h0
    simp only [hdeg2, Finsupp.degree_single] at hd
    omega
  have hne10 : ∀ r : Fin n, (Finsupp.single r 1 : Fin n →₀ ℕ) ≠ 0 := fun r h0 ↦ by
    have hr := congrArg (fun f : Fin n →₀ ℕ ↦ f r) h0; simp at hr
  have hcoord := congrArg h.coords heq
  have hιc : h.coords (ι fc * (x i * x j)) = Finsupp.single α2 fc := by
    rw [hxij]; exact h.coords_ι_mul_monomial fc α2
  have hι0 : h.coords (ι f0) = Finsupp.single 0 f0 := h.coords_ι f0
  have hιr : ∀ r : Fin n,
      h.coords (ι (fr r) * x r) = Finsupp.single (Finsupp.single r 1) (fr r) := fun r ↦ by
    rw [← monomial_single_one x r]; exact h.coords_ι_mul_monomial (fr r) _
  rw [h.coords_add, h.coords_add, h.coords_finset_sum, h.coords_zero, hιc, hι0] at hcoord
  simp_rw [hιr] at hcoord
  have hfc : fc = 0 := by
    have h2 := congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g α2) hcoord
    rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply_tvhd,
      Finsupp.zero_apply] at h2
    simpa [hne20, hne21] using h2
  have hf0 : f0 = 0 := by
    have h0 := congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g 0) hcoord
    rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply_tvhd,
      Finsupp.zero_apply] at h0
    simpa [hne20.symm, hne10] using h0
  refine ⟨hfc, hf0, fun r ↦ ?_⟩
  have hr :=
    congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g (Finsupp.single r 1)) hcoord
  have hs : ∀ m : Fin n, (Finsupp.single m 1 : Fin n →₀ ℕ) = Finsupp.single r 1 ↔ m = r := fun m ↦
    ⟨fun hm ↦ by by_contra hmr; have := congrArg (fun f ↦ f m) hm; simp [hmr] at this,
      fun hm ↦ hm ▸ rfl⟩
  rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply_tvhd,
    Finsupp.zero_apply] at hr
  simpa [(hne21 r).symm, (hne10 r).symm, Finsupp.single_apply, hs] using hr

private lemma mvPoly_mul_var_single_eq {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (i : Fin n)
    (f0 f1 : MvPolynomial (Fin 2) k) (heq : ι f0 + ι f1 * x i = 0) :
    f0 = 0 ∧ f1 = 0 := by
  let g1 : Fin n → MvPolynomial (Fin 2) k := fun r ↦ if r = i then f1 else 0
  have hsum : ι f0 + ∑ r : Fin n, ι (g1 r) * x r = 0 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun r _ hri ↦ by simp [g1, hri])]
    simpa [g1] using heq
  obtain ⟨hf0, hg1⟩ := mvPoly_mul_var_eq_tvhd h f0 g1 hsum
  exact ⟨hf0, by simpa [g1] using hg1 i⟩

private lemma pderiv_zero_aeval_X_zero {k : Type*} [CommRing k] (f : Polynomial k) :
    MvPolynomial.pderiv (0 : Fin 2) (Polynomial.aeval (MvPolynomial.X (R := k) 0) f) =
      Polynomial.aeval (MvPolynomial.X (R := k) 0) (Polynomial.derivative f) := by
  induction f using Polynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq, Polynomial.derivative_C_mul_X_pow, Derivation.leibniz,
      MvPolynomial.pderiv_C, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
    ring

private lemma aeval_X_zero_injective {k : Type*} [CommRing k] :
    Function.Injective (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) :
      Polynomial k →ₐ[k] MvPolynomial (Fin 2) k) := by
  intro f g hfg
  have hcomp : Polynomial.aeval (Polynomial.X : Polynomial k) =
      (MvPolynomial.aeval (fun l : Fin 2 ↦ if l = 0 then (Polynomial.X : Polynomial k) else 0)).comp
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) :
          Polynomial k →ₐ[k] MvPolynomial (Fin 2) k) :=
    Polynomial.algHom_ext (by simp)
  have heval := congrArg
    (MvPolynomial.aeval (fun l : Fin 2 ↦ if l = 0 then (Polynomial.X : Polynomial k) else 0)) hfg
  change (MvPolynomial.aeval _).comp (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))) f =
    (MvPolynomial.aeval _).comp (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))) g at heval
  rw [← hcomp] at heval
  simpa using heval

/-- Remark 4.3 (`L1993–2034`): in a two-variable skew PBW extension over
`k[t₁, t₂]` (`[CharZero k]`), a triangular relation `x_i t₂ = (t₂ + h(t₁)) x_i + p₁(t₁, t₂)`
admitting a twisted `t₁`-derivation `dt₀` forces `h'(t₁) = 0`, i.e., `h ∈ k` is constant. -/
theorem twoVar_secondType_const_of_twistedDeriv {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (i : Fin n) (fh : Polynomial k)
    (p1 : MvPolynomial (Fin 2) k)
    (hrel1 : x i * ι (MvPolynomial.X 1) =
      ι (MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) fh) * x i + ι p1)
    (dt0 : A →ₗ[k] A) (ν0 : A →ₐ[k] A)
    (hdt0_leib : ∀ u v : A, dt0 (u * v) = dt0 u * v + ν0 u * dt0 v)
    (hdt0_ι : ∀ f : MvPolynomial (Fin 2) k, dt0 (ι f) = ι (MvPolynomial.pderiv 0 f))
    (hdt0_x : dt0 (x i) = 0) :
    ∃ h0 : k, fh = Polynomial.C h0 := by
  have hd := congrArg dt0 hrel1
  rw [hdt0_leib, hdt0_x, zero_mul, zero_add, hdt0_ι, MvPolynomial.pderiv_X_of_ne (by decide),
    map_zero, mul_zero, map_add, hdt0_leib, hdt0_ι, hdt0_x, mul_zero, add_zero, hdt0_ι,
    map_add, MvPolynomial.pderiv_X_of_ne (by decide), zero_add,
    pderiv_zero_aeval_X_zero] at hd
  have hsum : ι (MvPolynomial.pderiv 0 p1) +
      ι (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (Polynomial.derivative fh)) * x i = 0 := by
    rw [add_comm]
    exact hd.symm
  have hderiv0 : Polynomial.derivative fh = 0 := by
    have hpd := (mvPoly_mul_var_single_eq h i _ _ hsum).2
    exact aeval_X_zero_injective (hpd.trans (map_zero _).symm)
  exact ⟨fh.coeff 0, Polynomial.eq_C_of_derivative_eq_zero hderiv0⟩

end Remark43

section HigherDim

private lemma twoVar_assoc_base_rel {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk) (i : Fin n) :
    ∀ l : Fin 2, ((a i l : k) - 1) * p i = 0 ∧ p i * (b i 0 - b i 1) = 0 := by
  have hCi : ∀ t : k, algebraMap k A t = ι (MvPolynomial.C t) := fun t ↦ by
    rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  have hxX : ∀ l : Fin 2,
      x i * ι (MvPolynomial.X l) =
        ι (MvPolynomial.C (a i l : k) * MvPolynomial.X l + MvPolynomial.C (b i l)) * x i +
          ι (MvPolynomial.C (p i)) := fun l ↦ by
    rw [hs.x_mul_X i l, Algebra.smul_def, Algebra.smul_def, hCi, hCi, hCi, map_add, map_mul,
      ← mul_assoc, add_mul]
  have h_comm : ∀ t : k, x i * ι (MvPolynomial.C t) = ι (MvPolynomial.C t) * x i := fun t ↦ by
    rw [← hCi t, ← Algebra.commutes]
  have hmul_lin : ∀ (l : Fin 2) (u v : k),
      x i * ι (MvPolynomial.C u * MvPolynomial.X l + MvPolynomial.C v) =
        ι (MvPolynomial.C u * (MvPolynomial.C (a i l : k) * MvPolynomial.X l +
          MvPolynomial.C (b i l)) + MvPolynomial.C v) * x i + ι (MvPolynomial.C (u * p i)) :=
    fun l u v ↦ by
      rw [map_add, map_mul, mul_add, ← mul_assoc, h_comm u, mul_assoc, hxX l, h_comm v,
        mul_add, ← mul_assoc, ← map_mul, ← map_mul, add_right_comm, ← add_mul, ← map_add]
      congr 2
      simp only [map_mul]
  have hstep : ∀ l m : Fin 2,
      (x i * ι (MvPolynomial.X l)) * ι (MvPolynomial.X m) =
        ι ((MvPolynomial.C (a i l : k) * MvPolynomial.X l + MvPolynomial.C (b i l)) *
          (MvPolynomial.C (a i m : k) * MvPolynomial.X m + MvPolynomial.C (b i m))) * x i +
          ι (MvPolynomial.C (p i) *
            (MvPolynomial.C (a i l : k) * MvPolynomial.X l + MvPolynomial.C (b i l) +
              MvPolynomial.X m)) := fun l m ↦ by
    rw [hxX l, add_mul, mul_assoc, hxX m, mul_add, ← mul_assoc, ← map_mul, ← map_mul,
      ← map_mul, add_assoc, ← map_add]
    congr 2
    ring
  have hcomm : (x i * ι (MvPolynomial.X 0)) * ι (MvPolynomial.X 1) -
      (x i * ι (MvPolynomial.X 1)) * ι (MvPolynomial.X 0) = 0 := by
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1),
      sub_self]
  rw [hstep 0 1, hstep 1 0] at hcomm
  have hpoly_eq :
      ι ((MvPolynomial.C (a i 0 : k) * MvPolynomial.X 0 + MvPolynomial.C (b i 0)) *
          (MvPolynomial.C (a i 1 : k) * MvPolynomial.X 1 + MvPolynomial.C (b i 1))) * x i =
        ι ((MvPolynomial.C (a i 1 : k) * MvPolynomial.X 1 + MvPolynomial.C (b i 1)) *
          (MvPolynomial.C (a i 0 : k) * MvPolynomial.X 0 + MvPolynomial.C (b i 0))) * x i := by
    congr 2; ring
  have hι0 : ι (MvPolynomial.C (p i) *
      ((MvPolynomial.C (a i 0 : k) * MvPolynomial.X 0 + MvPolynomial.C (b i 0) +
          MvPolynomial.X 1) -
        (MvPolynomial.C (a i 1 : k) * MvPolynomial.X 1 + MvPolynomial.C (b i 1) +
          MvPolynomial.X 0))) = 0 := by
    rw [mul_sub, map_sub]
    calc ι (MvPolynomial.C (p i) * _) - ι (MvPolynomial.C (p i) * _)
        = (ι _ * x i + ι _) - (ι _ * x i + ι _) := by rw [hpoly_eq]; abel
      _ = 0 := hcomm
  have hpoly0 := h.injective (hι0.trans (map_zero ι).symm)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have heval0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : k))) hpoly0
  have hevalX0 :=
    congrArg (MvPolynomial.eval (fun l : Fin 2 ↦ if l = 0 then (1 : k) else 0)) hpoly0
  have hevalX1 :=
    congrArg (MvPolynomial.eval (fun l : Fin 2 ↦ if l = 1 then (1 : k) else 0)) hpoly0
  simp only [map_mul, map_sub, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero,
    h01, h10, ↓reduceIte] at heval0 hevalX0 hevalX1
  have ha0 : ((a i 0 : k) - 1) * p i = 0 := by linear_combination hevalX0 - heval0
  have ha1 : ((a i 1 : k) - 1) * p i = 0 := by linear_combination -hevalX1 + heval0
  have hpb : p i * (b i 0 - b i 1) = 0 := by linear_combination heval0
  intro l
  fin_cases l
  · exact ⟨ha0, hpb⟩
  · exact ⟨ha1, hpb⟩

/-- Associativity `x_i (t₁ t₂) = x_i (t₂ t₁)` of a two-variable skew PBW extension forces
`p_i (b_{i,0} - b_{i,1}) = 0` for every generator `i : Fin n`. -/
theorem twoVar_p_b_eq_of_isTwoVarSkewPBW {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk) (i : Fin n) :
    p i * (b i 0 - b i 1) = 0 :=
  (twoVar_assoc_base_rel hs i 0).2

/-- Associativity of a two-variable skew PBW extension automatically forces `TwoVarNuTConds`. -/
theorem twoVarNuTConds_of_isTwoVarSkewPBW {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk) :
    TwoVarNuTConds a p q0 qk := by
  rw [twoVarNuTConds_iff]
  refine ⟨fun l i ↦ (twoVar_assoc_base_rel hs i l).1, fun l i j hij ↦ ?_⟩
  have hCi : ∀ t : k, algebraMap k A t = ι (MvPolynomial.C t) := fun t ↦ by
    rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  have hsm : ∀ (t : k) (z : A), t • z = ι (MvPolynomial.C t) * z := fun t z ↦ by
    rw [Algebra.smul_def, hCi]
  have h_comm : ∀ (r : Fin n) (t : k),
      x r * ι (MvPolynomial.C t) = ι (MvPolynomial.C t) * x r := fun r t ↦ by
    rw [← hCi t, ← Algebra.commutes]
  let lin : Fin n → MvPolynomial (Fin 2) k := fun r ↦
    MvPolynomial.C (a r l : k) * MvPolynomial.X l + MvPolynomial.C (b r l)
  have hxX : ∀ r : Fin n, x r * ι (MvPolynomial.X l) = ι (lin r) * x r + ι (MvPolynomial.C (p r)) :=
    fun r ↦ by
      rw [hs.x_mul_X r l, Algebra.smul_def, Algebra.smul_def, hCi, hCi, hCi, map_add, map_mul,
        ← mul_assoc, add_mul]
  have hmul_lin : ∀ (r : Fin n) (u v : k),
      x r * ι (MvPolynomial.C u * MvPolynomial.X l + MvPolynomial.C v) =
        ι (MvPolynomial.C (u * (a r l : k)) * MvPolynomial.X l +
          MvPolynomial.C (u * b r l + v)) * x r + ι (MvPolynomial.C (u * p r)) := fun r u v ↦ by
    rw [map_add, map_mul, mul_add, ← mul_assoc, h_comm r u, mul_assoc, hxX r, h_comm r v,
      mul_add, ← mul_assoc, ← map_mul, ← map_mul, add_right_comm, ← add_mul, ← map_add]
    congr 2
    · congr 1; simp only [lin, map_mul, map_add]; ring
    · simp only [map_mul]
  have hxx : x j * x i =
      ι (MvPolynomial.C (c i j : k)) * (x i * x j) + ι (MvPolynomial.C (q0 i j)) +
        ∑ r : Fin n, ι (MvPolynomial.C (qk i j r)) * x r := by
    simp_rw [← hsm, ← hCi]; exact hs.mul_var_lt hij
  have hLHS : (x j * x i) * ι (MvPolynomial.X l) =
      ι (MvPolynomial.C (c i j : k) * (MvPolynomial.C ((a j l : k) * (a i l : k)) *
          MvPolynomial.X l + MvPolynomial.C ((a j l : k) * b i l + b j l))) * (x i * x j) +
        ι (MvPolynomial.C (q0 i j) * MvPolynomial.X l +
          MvPolynomial.C (∑ r : Fin n, qk i j r * p r)) +
        ∑ r : Fin n, ι (MvPolynomial.C (qk i j r) * lin r +
          (if r = i then MvPolynomial.C ((c i j : k) * p j) else 0) +
          (if r = j then MvPolynomial.C ((c i j : k) * ((a j l : k) * p i)) else 0)) * x r := by
    have ht1 : (ι (MvPolynomial.C (c i j : k)) * (x i * x j)) * ι (MvPolynomial.X l) =
        ι (MvPolynomial.C (c i j : k) * (MvPolynomial.C ((a j l : k) * (a i l : k)) *
            MvPolynomial.X l + MvPolynomial.C ((a j l : k) * b i l + b j l))) * (x i * x j) +
          ι (MvPolynomial.C ((c i j : k) * ((a j l : k) * p i))) * x j +
          ι (MvPolynomial.C ((c i j : k) * p j)) * x i := by
      rw [mul_assoc (ι (MvPolynomial.C (c i j : k))), mul_assoc (x i) (x j) (ι (MvPolynomial.X l)),
        hxX j, mul_add (x i), ← mul_assoc (x i) (ι (lin j)) (x j), hmul_lin i (a j l : k) (b j l),
        h_comm i (p j), add_mul]
      simp only [mul_add, ← mul_assoc, ← map_mul, map_add]
    have ht2 : ι (MvPolynomial.C (q0 i j)) * ι (MvPolynomial.X l) =
        ι (MvPolynomial.C (q0 i j) * MvPolynomial.X l) := by rw [← map_mul]
    have ht3 : (∑ r : Fin n, ι (MvPolynomial.C (qk i j r)) * x r) * ι (MvPolynomial.X l) =
        ι (MvPolynomial.C (∑ r : Fin n, qk i j r * p r)) +
          ∑ r : Fin n, ι (MvPolynomial.C (qk i j r) * lin r) * x r := by
      rw [Finset.sum_mul, map_sum, map_sum]
      have hstep : ∀ r : Fin n, (ι (MvPolynomial.C (qk i j r)) * x r) * ι (MvPolynomial.X l) =
          ι (MvPolynomial.C (qk i j r * p r)) + ι (MvPolynomial.C (qk i j r) * lin r) * x r :=
        fun r ↦ by
          rw [mul_assoc, hxX r, mul_add, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, add_comm]
      simp_rw [hstep, Finset.sum_add_distrib]
    have hsum_split : (∑ r : Fin n, ι (MvPolynomial.C (qk i j r) * lin r +
          (if r = i then MvPolynomial.C ((c i j : k) * p j) else 0) +
          (if r = j then MvPolynomial.C ((c i j : k) * ((a j l : k) * p i)) else 0)) * x r) =
        (∑ r : Fin n, ι (MvPolynomial.C (qk i j r) * lin r) * x r) +
          ι (MvPolynomial.C ((c i j : k) * p j)) * x i +
          ι (MvPolynomial.C ((c i j : k) * ((a j l : k) * p i))) * x j := by
      simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      have hi_sum :
          (∑ r : Fin n, ι (if r = i then MvPolynomial.C ((c i j : k) * p j) else 0) * x r) =
          ι (MvPolynomial.C ((c i j : k) * p j)) * x i := by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun r _ hri ↦ by simp [hri])]; simp
      have hj_sum : (∑ r : Fin n,
            ι (if r = j then MvPolynomial.C ((c i j : k) * ((a j l : k) * p i)) else 0) * x r) =
          ι (MvPolynomial.C ((c i j : k) * ((a j l : k) * p i))) * x j := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun r _ hrj ↦ by simp [hrj])]; simp
      rw [hi_sum, hj_sum]
    rw [hxx, add_mul, add_mul, ht1, ht2, ht3, hsum_split]
    simp only [map_add]
    abel
  let mji : MvPolynomial (Fin 2) k :=
    MvPolynomial.C ((a i l : k) * (a j l : k)) * MvPolynomial.X l +
      MvPolynomial.C ((a i l : k) * b j l + b i l)
  have hRHS : x j * (x i * ι (MvPolynomial.X l)) =
      ι (mji * MvPolynomial.C (c i j : k)) * (x i * x j) +
        ι (mji * MvPolynomial.C (q0 i j)) +
        ∑ r : Fin n, ι (mji * MvPolynomial.C (qk i j r) +
          (if r = i then MvPolynomial.C ((a i l : k) * p j) else 0) +
          (if r = j then MvPolynomial.C (p i) else 0)) * x r := by
    have hterm : x j * (x i * ι (MvPolynomial.X l)) =
        ι mji * (x j * x i) + ι (MvPolynomial.C ((a i l : k) * p j)) * x i +
          ι (MvPolynomial.C (p i)) * x j := by
      rw [hxX i, mul_add, ← mul_assoc, hmul_lin j (a i l : k) (b i l), h_comm j (p i), add_mul]
      dsimp only [mji]
      simp only [mul_assoc]
    have hsub : ι mji * (x j * x i) =
        ι (mji * MvPolynomial.C (c i j : k)) * (x i * x j) +
          ι (mji * MvPolynomial.C (q0 i j)) +
          ∑ r : Fin n, ι (mji * MvPolynomial.C (qk i j r)) * x r := by
      rw [hxx, mul_add, mul_add, ← mul_assoc, ← map_mul, ← map_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc, ← map_mul]
    have hsum_split : (∑ r : Fin n, ι (mji * MvPolynomial.C (qk i j r) +
          (if r = i then MvPolynomial.C ((a i l : k) * p j) else 0) +
          (if r = j then MvPolynomial.C (p i) else 0)) * x r) =
        (∑ r : Fin n, ι (mji * MvPolynomial.C (qk i j r)) * x r) +
          ι (MvPolynomial.C ((a i l : k) * p j)) * x i + ι (MvPolynomial.C (p i)) * x j := by
      simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      have hi_sum : (∑ r : Fin n,
            ι (if r = i then MvPolynomial.C ((a i l : k) * p j) else 0) * x r) =
          ι (MvPolynomial.C ((a i l : k) * p j)) * x i := by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun r _ hri ↦ by simp [hri])]; simp
      have hj_sum : (∑ r : Fin n, ι (if r = j then MvPolynomial.C (p i) else 0) * x r) =
          ι (MvPolynomial.C (p i)) * x j := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun r _ hrj ↦ by simp [hrj])]; simp
      rw [hi_sum, hj_sum]
    rw [hterm, hsub, hsum_split]
    abel
  have hdiff : (x j * x i) * ι (MvPolynomial.X l) - x j * (x i * ι (MvPolynomial.X l)) = 0 :=
    sub_eq_zero.mpr (mul_assoc _ _ _)
  rw [hLHS, hRHS] at hdiff
  let fc : MvPolynomial (Fin 2) k :=
    MvPolynomial.C (c i j : k) * (MvPolynomial.C ((a j l : k) * (a i l : k)) * MvPolynomial.X l +
      MvPolynomial.C ((a j l : k) * b i l + b j l)) - mji * MvPolynomial.C (c i j : k)
  let f0 : MvPolynomial (Fin 2) k :=
    (MvPolynomial.C (q0 i j) * MvPolynomial.X l + MvPolynomial.C (∑ r : Fin n, qk i j r * p r)) -
      mji * MvPolynomial.C (q0 i j)
  let fr : Fin n → MvPolynomial (Fin 2) k := fun r ↦
    (MvPolynomial.C (qk i j r) * lin r +
      (if r = i then MvPolynomial.C ((c i j : k) * p j) else 0) +
      (if r = j then MvPolynomial.C ((c i j : k) * ((a j l : k) * p i)) else 0)) -
    (mji * MvPolynomial.C (qk i j r) +
      (if r = i then MvPolynomial.C ((a i l : k) * p j) else 0) +
      (if r = j then MvPolynomial.C (p i) else 0))
  have hcomb : ι fc * (x i * x j) + ι f0 + ∑ r : Fin n, ι (fr r) * x r = 0 := by
    dsimp only [fc, f0, fr]
    simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← hdiff]
    abel
  obtain ⟨_, hf0, hfr⟩ := mvPoly_mul_var_deg2_eq_tvhd h hij fc f0 fr hcomb
  have hq0_0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : k))) hf0
  have hq0_l := congrArg (MvPolynomial.eval (fun t : Fin 2 ↦ if t = l then (1 : k) else 0)) hf0
  simp only [f0, mji, map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_zero, ↓reduceIte] at hq0_0 hq0_l
  refine ⟨by linear_combination -(hq0_l - hq0_0), fun r ↦ ?_⟩
  have hqr_0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : k))) (hfr r)
  have hqr_l :=
    congrArg (MvPolynomial.eval (fun t : Fin 2 ↦ if t = l then (1 : k) else 0)) (hfr r)
  simp only [fr, mji, lin, apply_ite (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : k))),
    apply_ite (MvPolynomial.eval (fun t : Fin 2 ↦ if t = l then (1 : k) else 0)),
    map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero,
    ↓reduceIte] at hqr_0 hqr_l
  linear_combination -(hqr_l - hqr_0)

/-- Repaired conditions `(4.56)–(4.63)` for simultaneous extension of `ν_{t_1}, ν_{t_2}, ν_{x_s}`
(`s : Fin n`) in Sections 4.2–4.3 (Propositions 4.4 and 4.6), repairing the missing `s ≠ i, j`
and `k ≠ s, i, j` exclusions in `(4.59)`/`(4.62)` and `q_{s,k}^{(s)}` in the `k > s` sum of
`(4.63)` (while `TwoVarNuTConds` is forced automatically by associativity via
`twoVarNuTConds_of_isTwoVarSkewPBW`). -/
def TwoVarNRepairedConds {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) : Prop :=
  (∀ (l : Fin 2) (s i : Fin n), s ≠ i → b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1)) ∧
  (∀ (l : Fin 2) (s i : Fin n), s ≠ i → spbwVarW c qk s i * ((a i l : k) - 1) = 0) ∧
  (∀ (l : Fin 2) (s i : Fin n), s ≠ i →
    p i * ((spbwVarU c s i : k) - (a s l : k)) = b i l * spbwVarW c qk s i) ∧
  (∀ i j s : Fin n, i < j → s ≠ i → s ≠ j →
    ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * qk i j s = 0) ∧
  (∀ i j s : Fin n, i < j →
    spbwVarW c qk s j * ((c i j : k) - 1) = qk i j i * ((spbwVarU c s j : k) - 1)) ∧
  (∀ i j s : Fin n, i < j →
    spbwVarW c qk s i * ((c i j : k) - 1) = qk i j j * ((spbwVarU c s i : k) - 1)) ∧
  (∀ i j s r : Fin n, i < j → r ≠ s → r ≠ i → r ≠ j →
    ((spbwVarU c s j : k) * (spbwVarU c s i : k) - (spbwVarU c s r : k)) * qk i j r = 0) ∧
  (∀ i j s : Fin n, i < j →
    (∑ r : Fin n, if r < s then -qk i j r * spbwVarW c qk s r else 0) -
      (∑ r : Fin n, if s < r then qk i j r * spbwVarW c qk s r else 0) +
      spbwVarW c qk s i * spbwVarW c qk s j * (1 - (c i j : k)) +
      ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j = 0)

theorem twoVarNRepairedConds_def {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    TwoVarNRepairedConds a b p c q0 qk =
      ((∀ (l : Fin 2) (s i : Fin n), s ≠ i →
        b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1)) ∧
      (∀ (l : Fin 2) (s i : Fin n), s ≠ i → spbwVarW c qk s i * ((a i l : k) - 1) = 0) ∧
      (∀ (l : Fin 2) (s i : Fin n), s ≠ i →
        p i * ((spbwVarU c s i : k) - (a s l : k)) = b i l * spbwVarW c qk s i) ∧
      (∀ i j s : Fin n, i < j → s ≠ i → s ≠ j →
        ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * qk i j s = 0) ∧
      (∀ i j s : Fin n, i < j →
        spbwVarW c qk s j * ((c i j : k) - 1) = qk i j i * ((spbwVarU c s j : k) - 1)) ∧
      (∀ i j s : Fin n, i < j →
        spbwVarW c qk s i * ((c i j : k) - 1) = qk i j j * ((spbwVarU c s i : k) - 1)) ∧
      (∀ i j s r : Fin n, i < j → r ≠ s → r ≠ i → r ≠ j →
        ((spbwVarU c s j : k) * (spbwVarU c s i : k) - (spbwVarU c s r : k)) * qk i j r = 0) ∧
      (∀ i j s : Fin n, i < j →
        (∑ r : Fin n, if r < s then -qk i j r * spbwVarW c qk s r else 0) -
          (∑ r : Fin n, if s < r then qk i j r * spbwVarW c qk s r else 0) +
          spbwVarW c qk s i * spbwVarW c qk s j * (1 - (c i j : k)) +
          ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j = 0)) := by
  rfl

theorem twoVarNRepairedConds_iff {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    TwoVarNRepairedConds a b p c q0 qk ↔
      (∀ (l : Fin 2) (s i : Fin n), s ≠ i →
        b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1)) ∧
      (∀ (l : Fin 2) (s i : Fin n), s ≠ i → spbwVarW c qk s i * ((a i l : k) - 1) = 0) ∧
      (∀ (l : Fin 2) (s i : Fin n), s ≠ i →
        p i * ((spbwVarU c s i : k) - (a s l : k)) = b i l * spbwVarW c qk s i) ∧
      (∀ i j s : Fin n, i < j → s ≠ i → s ≠ j →
        ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * qk i j s = 0) ∧
      (∀ i j s : Fin n, i < j →
        spbwVarW c qk s j * ((c i j : k) - 1) = qk i j i * ((spbwVarU c s j : k) - 1)) ∧
      (∀ i j s : Fin n, i < j →
        spbwVarW c qk s i * ((c i j : k) - 1) = qk i j j * ((spbwVarU c s i : k) - 1)) ∧
      (∀ i j s r : Fin n, i < j → r ≠ s → r ≠ i → r ≠ j →
        ((spbwVarU c s j : k) * (spbwVarU c s i : k) - (spbwVarU c s r : k)) * qk i j r = 0) ∧
      (∀ i j s : Fin n, i < j →
        (∑ r : Fin n, if r < s then -qk i j r * spbwVarW c qk s r else 0) -
          (∑ r : Fin n, if s < r then qk i j r * spbwVarW c qk s r else 0) +
          spbwVarW c qk s i * spbwVarW c qk s j * (1 - (c i j : k)) +
          ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j = 0) := by
  exact Iff.rfl

private lemma twoVarN_repaired_to_conds {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k)
    (hs : IsTwoVarSkewPBW h a b p c q0 qk) (hrep : TwoVarNRepairedConds a b p c q0 qk) :
    TwoVarNuTConds a p q0 qk ∧ TwoVarNuXConds a b p c q0 qk := by
  have hT := twoVarNuTConds_of_isTwoVarSkewPBW hs
  rw [twoVarNRepairedConds_iff] at hrep
  rcases hrep with ⟨h56, h57, h58, h59, h60, h61, h62, h63⟩
  have hT' := (twoVarNuTConds_iff a p q0 qk).mp hT
  refine ⟨hT, (twoVarNuXConds_iff a b p c q0 qk).mpr
      ⟨h56, h57, fun l s i hsi ↦ (twoVar_458_iff a b p c qk h56 h57 l hsi).mpr (h58 l s i hsi),
        fun l s ↦ ?_, (skewPBWVarAutoConds_iff c q0 qk).mpr fun s i j hij ↦ ?_⟩⟩
  · have h1 : (a s l : k) * (p s * (((a s l)⁻¹ : kˣ) - 1)) = -(((a s l : k) - 1) * p s) := by
      have hinv : (a s l : k) * (((a s l)⁻¹ : kˣ) : k) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (a s l : k) * (p s * (((a s l)⁻¹ : kˣ) - 1))
          = p s * ((a s l : k) * (((a s l)⁻¹ : kˣ) : k) - (a s l : k)) := by ring
        _ = -(((a s l : k) - 1) * p s) := by rw [hinv]; ring
    rw [hT'.1 l s, neg_zero] at h1
    exact mul_left_cancel₀ (a s l).ne_zero (h1.trans (mul_zero _).symm)
  · refine (skewPBWVarAutoSlice_iff c q0 qk s i j).mpr
      ⟨fun hsi hsj ↦ h59 i j s hij hsi hsj,
       by linear_combination -(h60 i j s hij),
       by linear_combination -(h61 i j s hij),
       fun r hrs hri hrj ↦ h62 i j s r hij hrs hri hrj,
       ?_⟩
    have hsplit : (∑ r : Fin n, if r < s then -qk i j r * spbwVarW c qk s r else 0) -
        (∑ r : Fin n, if s < r then qk i j r * spbwVarW c qk s r else 0) =
        -(∑ r : Fin n, qk i j r * spbwVarW c qk s r) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rcases lt_trichotomy r s with hrs | rfl | hsr
      · have hnot : ¬ s < r := not_lt.mpr hrs.le
        simp [hrs, hnot]
      · simp
      · have hnot : ¬ r < s := not_lt.mpr hsr.le
        simp [hsr, hnot]
    have h63' := h63 i j s hij
    rw [hsplit] at h63'
    linear_combination h63'

/-- Proposition 4.6: under the repaired `TwoVarNRepairedConds`, the
maps `ν_{t₁}, ν_{t₂}, ν_{x_s}` (`s : Fin n`) simultaneously extend to commuting algebra
automorphisms of `IsTwoVarSkewPBW`. -/
theorem twoVarN_auto_and_comm {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ}
    {b : Fin n → Fin 2 → k} {p : Fin n → k} {c : Fin n → Fin n → kˣ}
    {q0 : Fin n → Fin n → k} {qk : Fin n → Fin n → Fin n → k}
    (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (hc : TwoVarNRepairedConds a b p c q0 qk) :
    ∃ (νt : Fin 2 → (A ≃ₐ[k] A)) (νx : Fin n → (A ≃ₐ[k] A)),
      (∀ (l : Fin 2) (f : MvPolynomial (Fin 2) k), νt l (ι f) = ι f) ∧
      (∀ (l : Fin 2) (i : Fin n), νt l (x i) = (a i l : k) • x i) ∧
      (∀ (s : Fin n) (f : MvPolynomial (Fin 2) k),
        νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f)) ∧
      (∀ s : Fin n, νx s (x s) = x s) ∧
      (∀ s j : Fin n, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
      (∀ s i : Fin n, i < s →
        νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
          algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) ∧
      (∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y)) ∧
      (∀ (l : Fin 2) (s : Fin n) (y : A), νt l (νx s y) = νx s (νt l y)) ∧
      (∀ (r s : Fin n) (y : A), νx r (νx s y) = νx s (νx r y)) :=
  let ⟨hT, hX⟩ := twoVarN_repaired_to_conds a b p c q0 qk hs hc
  twoVar_auto_of_conds hs hT hX

/-- Theorem 4.7: any `n`-generator two-variable skew PBW extension over a
characteristic-zero field satisfying `TwoVarNRepairedConds` and off-pair vanishing
`q_{i,j}^{(s)} = 0` (`s ≠ i, j`) is differentially smooth. -/
theorem twoVarN_isDifferentiallySmooth {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ}
    {b : Fin n → Fin 2 → k} {p : Fin n → k} {c : Fin n → Fin n → kˣ}
    {q0 : Fin n → Fin n → k} {qk : Fin n → Fin n → Fin n → k}
    (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (hc : TwoVarNRepairedConds a b p c q0 qk)
    (hqk_zero : ∀ i j s : Fin n, i < j → s ≠ i → s ≠ j → qk i j s = 0) :
    IsDifferentiallySmooth k A :=
  let ⟨hT, hX⟩ := twoVarN_repaired_to_conds a b p c q0 qk hs hc
  twoVar_isDifferentiallySmooth_of_conds hs hT hX hqk_zero

/-- Proposition 4.4: 3-generator specialization of
`twoVarN_auto_and_comm`. -/
theorem twoVar3_auto_and_comm {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {x : Fin 3 → A}
    {h : IsSkewPBWExtension ι.toRingHom 3 x} {a : Fin 3 → Fin 2 → kˣ}
    {b : Fin 3 → Fin 2 → k} {p : Fin 3 → k} {c : Fin 3 → Fin 3 → kˣ}
    {q0 : Fin 3 → Fin 3 → k} {qk : Fin 3 → Fin 3 → Fin 3 → k}
    (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (hc : TwoVarNRepairedConds a b p c q0 qk) :
    ∃ (νt : Fin 2 → (A ≃ₐ[k] A)) (νx : Fin 3 → (A ≃ₐ[k] A)),
      (∀ (l : Fin 2) (f : MvPolynomial (Fin 2) k), νt l (ι f) = ι f) ∧
      (∀ (l : Fin 2) (i : Fin 3), νt l (x i) = (a i l : k) • x i) ∧
      (∀ (s : Fin 3) (f : MvPolynomial (Fin 2) k),
        νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f)) ∧
      (∀ s : Fin 3, νx s (x s) = x s) ∧
      (∀ s j : Fin 3, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
      (∀ s i : Fin 3, i < s →
        νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
          algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) ∧
      (∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y)) ∧
      (∀ (l : Fin 2) (s : Fin 3) (y : A), νt l (νx s y) = νx s (νt l y)) ∧
      (∀ (r s : Fin 3) (y : A), νx r (νx s y) = νx s (νx r y)) :=
  twoVarN_auto_and_comm hs hc

/-- Theorem 4.5: 3-generator specialization of
`twoVarN_isDifferentiallySmooth`. -/
theorem twoVar3_isDifferentiallySmooth {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {x : Fin 3 → A}
    {h : IsSkewPBWExtension ι.toRingHom 3 x} {a : Fin 3 → Fin 2 → kˣ}
    {b : Fin 3 → Fin 2 → k} {p : Fin 3 → k} {c : Fin 3 → Fin 3 → kˣ}
    {q0 : Fin 3 → Fin 3 → k} {qk : Fin 3 → Fin 3 → Fin 3 → k}
    (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (hc : TwoVarNRepairedConds a b p c q0 qk)
    (hqk_zero : ∀ i j s : Fin 3, i < j → s ≠ i → s ≠ j → qk i j s = 0) :
    IsDifferentiallySmooth k A :=
  twoVarN_isDifferentiallySmooth hs hc hqk_zero

end HigherDim

end Papers.arxiv_2409_18947

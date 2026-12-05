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

public import Papers.arxiv_2409_18947.SingleVar

/-!
# Three- and `n`-Generator Single-Variable Skew PBW Extensions (Sections 3.2–3.3)

Formalizes the higher-generator single-variable results of `arXiv:2409.18947v1`:

- `IsSingleVarTableNValid`: conditions `(a)–(d)` of Table 2 (`n = 3`) and Table 3 (general `n`).
- `singleVar_b_a_compat_of_isSingleVarSkewPBW`: associativity of `IsSingleVarSkewPBW` forces
  `b_r (a_{r'} - 1) = b_{r'} (a_r - 1)` for all `r, r'`.
- `singleVarTableN_auto_and_comm` and `singleVarTableN_isDifferentiallySmooth`: Lemma 3.6 and
  Theorem 3.7, together with the three-generator specializations `singleVar3_table2_auto_and_comm`
  (Proposition 3.4) and `singleVar3_table2_isDifferentiallySmooth` (Theorem 3.5).
- `dualFormPairs_rescale_units` and `dualFormPairs_nonunique_of_ne_zero`: formalization of
  Remark 3.8 (`L1461–1463`), proving that dual-form decompositions in Proposition 2.9 are never
  unique once `n ≥ 1` and `2 ≠ 0` in `k`.

## Formalization Notes

None (the `[CharZero k]` and positive-characteristic connectedness considerations of Theorems 3.5
and 3.7 are documented in `Papers.arxiv_2409_18947.ErrataOneVar` and
`Papers/arxiv_2409_18947/README.md`).
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus Polynomial SkewPBW

section TableN

private lemma finsupp_finset_sum_apply_svhd {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ c ∈ s, f c) a = ∑ c ∈ s, f c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Finsupp.add_apply, ih]

private lemma poly_mul_var_deg2_eq_svhd {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) {i j : Fin n} (hij : i < j)
    (fc f0 : Polynomial k) (fr : Fin n → Polynomial k)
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
    have h2 := congrArg (fun g : (Fin n →₀ ℕ) →₀ Polynomial k ↦ g α2) hcoord
    rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply_svhd,
      Finsupp.zero_apply] at h2
    simpa [hne20, hne21] using h2
  have hf0 : f0 = 0 := by
    have h0 := congrArg (fun g : (Fin n →₀ ℕ) →₀ Polynomial k ↦ g 0) hcoord
    rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply_svhd,
      Finsupp.zero_apply] at h0
    simpa [hne20.symm, hne10] using h0
  refine ⟨hfc, hf0, fun r ↦ ?_⟩
  have hr := congrArg (fun g : (Fin n →₀ ℕ) →₀ Polynomial k ↦ g (Finsupp.single r 1)) hcoord
  have hs : ∀ m : Fin n, (Finsupp.single m 1 : Fin n →₀ ℕ) = Finsupp.single r 1 ↔ m = r := fun m ↦
    ⟨fun hm ↦ by by_contra hmr; have := congrArg (fun f ↦ f m) hm; simp [hmr] at this,
      fun hm ↦ hm ▸ rfl⟩
  rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply_svhd, Finsupp.zero_apply] at hr
  simpa [(hne21 r).symm, (hne10 r).symm, Finsupp.single_apply, hs] using hr

/-- Associativity `(x_j x_i) t = x_j (x_i t)` of a single-variable skew PBW extension forces
`b_r (a_{r'} - 1) = b_{r'} (a_r - 1)` for all `r, r' : Fin n`. -/
theorem singleVar_b_a_compat_of_isSingleVarSkewPBW {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk) :
    ∀ r r' : Fin n, b r * ((a r' : k) - 1) = b r' * ((a r : k) - 1) := by
  have hlt : ∀ {i j : Fin n}, i < j → b i * ((a j : k) - 1) = b j * ((a i : k) - 1) := by
    intro i j hij
    have hCi : ∀ t : k, algebraMap k A t = ι (C t) := fun t ↦ by
      rw [← Polynomial.algebraMap_eq, ι.commutes]
    have hsm : ∀ (t : k) (z : A), t • z = ι (C t) * z := fun t z ↦ by
      rw [Algebra.smul_def, hCi]
    have hmul_ι : ∀ (r : Fin n) (g : Polynomial k),
        x r * ι g = ι (polyAffineEndo (a r : k) (b r) g) * x r +
          ι (polyDividedDiff (a r : k) (b r) (p r) g) := fun r g ↦ by
      have hm := h.mul_ι_eq r g
      rw [← h.sigmaAlgHom_apply, ← h.sigmaDerivation_apply] at hm
      change x r * ι g = ι (h.sigmaAlgHom r g) * x r + ι (h.sigmaDerivation r g) at hm
      rw [hs.sigmaDerivation_apply_eq r, hs.sigmaAlgHom_eq r] at hm
      exact hm
    let lin : Fin n → Polynomial k := fun r ↦ C (a r : k) * X + C (b r)
    have hxX : ∀ r : Fin n, x r * ι X = ι (lin r) * x r + ι (p r) := fun r ↦ by
      simpa [lin, polyAffineEndo_X, polyDividedDiff_X] using hmul_ι r X
    have hxx : x j * x i =
        ι (C (c i j : k)) * (x i * x j) + ι (C (q0 i j)) + ∑ r : Fin n, ι (C (qk i j r)) * x r :=
      by simp_rw [← hsm, ← hCi]; exact hs.mul_var_lt hij
    let σi := polyAffineEndo (a i : k) (b i)
    let δi := polyDividedDiff (a i : k) (b i) (p i)
    let σj := polyAffineEndo (a j : k) (b j)
    let δj := polyDividedDiff (a j : k) (b j) (p j)
    have hLHS : (x j * x i) * ι X =
        ι (C (c i j : k) * σi (lin j)) * (x i * x j) +
          ι (C (c i j : k) * δi (p j) + C (q0 i j) * X + ∑ r : Fin n, C (qk i j r) * p r) +
          ∑ r : Fin n, ι (C (qk i j r) * lin r +
            (if r = i then C (c i j : k) * σi (p j) else 0) +
            (if r = j then C (c i j : k) * δi (lin j) else 0)) * x r := by
      have ht1 : (ι (C (c i j : k)) * (x i * x j)) * ι X =
          ι (C (c i j : k) * σi (lin j)) * (x i * x j) +
            ι (C (c i j : k) * δi (lin j)) * x j + ι (C (c i j : k) * σi (p j)) * x i +
            ι (C (c i j : k) * δi (p j)) := by
        rw [mul_assoc (ι (C (c i j : k))), mul_assoc (x i) (x j) (ι X), hxX j, mul_add (x i),
          ← mul_assoc (x i) (ι (lin j)) (x j), hmul_ι i (lin j), hmul_ι i (p j), add_mul]
        dsimp only [σi, δi]
        simp only [mul_add, ← mul_assoc, ← map_mul]
        abel
      have ht2 : ι (C (q0 i j)) * ι X = ι (C (q0 i j) * X) := by rw [← map_mul]
      have ht3 : (∑ r : Fin n, ι (C (qk i j r)) * x r) * ι X =
          ι (∑ r : Fin n, C (qk i j r) * p r) + ∑ r : Fin n, ι (C (qk i j r) * lin r) * x r := by
        rw [Finset.sum_mul, map_sum]
        have hstep : ∀ r : Fin n, (ι (C (qk i j r)) * x r) * ι X =
            ι (C (qk i j r) * p r) + ι (C (qk i j r) * lin r) * x r := fun r ↦ by
          rw [mul_assoc, hxX r, mul_add, ← mul_assoc, ← map_mul, ← map_mul, add_comm]
        simp_rw [hstep, Finset.sum_add_distrib]
      have hsum_split : (∑ r : Fin n, ι (C (qk i j r) * lin r +
            (if r = i then C (c i j : k) * σi (p j) else 0) +
            (if r = j then C (c i j : k) * δi (lin j) else 0)) * x r) =
          (∑ r : Fin n, ι (C (qk i j r) * lin r) * x r) +
            ι (C (c i j : k) * σi (p j)) * x i + ι (C (c i j : k) * δi (lin j)) * x j := by
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
        have hi_sum : (∑ r : Fin n, ι (if r = i then C (c i j : k) * σi (p j) else 0) * x r) =
            ι (C (c i j : k) * σi (p j)) * x i := by
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
            (fun r _ hri ↦ by simp [hri])]
          simp
        have hj_sum : (∑ r : Fin n, ι (if r = j then C (c i j : k) * δi (lin j) else 0) * x r) =
            ι (C (c i j : k) * δi (lin j)) * x j := by
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
            (fun r _ hrj ↦ by simp [hrj])]
          simp
        rw [hi_sum, hj_sum]
      rw [hxx, add_mul, add_mul, ht1, ht2, ht3, hsum_split]
      simp only [map_add]
      abel
    have hRHS : x j * (x i * ι X) =
        ι (σj (lin i) * C (c i j : k)) * (x i * x j) +
          ι (σj (lin i) * C (q0 i j) + δj (p i)) +
          ∑ r : Fin n, ι (σj (lin i) * C (qk i j r) +
            (if r = i then δj (lin i) else 0) + (if r = j then σj (p i) else 0)) * x r := by
      have hterm : x j * (x i * ι X) =
          ι (σj (lin i)) * (x j * x i) + ι (δj (lin i)) * x i +
            ι (σj (p i)) * x j + ι (δj (p i)) := by
        rw [hxX i, mul_add, ← mul_assoc, hmul_ι j (lin i), hmul_ι j (p i), add_mul]
        dsimp only [σj, δj]
        simp only [mul_assoc]
        abel
      have hsub : ι (σj (lin i)) * (x j * x i) =
          ι (σj (lin i) * C (c i j : k)) * (x i * x j) + ι (σj (lin i) * C (q0 i j)) +
            ∑ r : Fin n, ι (σj (lin i) * C (qk i j r)) * x r := by
        rw [hxx, mul_add, mul_add, ← mul_assoc, ← map_mul, ← map_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_assoc, ← map_mul]
      have hsum_split : (∑ r : Fin n, ι (σj (lin i) * C (qk i j r) +
            (if r = i then δj (lin i) else 0) + (if r = j then σj (p i) else 0)) * x r) =
          (∑ r : Fin n, ι (σj (lin i) * C (qk i j r)) * x r) +
            ι (δj (lin i)) * x i + ι (σj (p i)) * x j := by
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
        have hi_sum : (∑ r : Fin n, ι (if r = i then δj (lin i) else 0) * x r) =
            ι (δj (lin i)) * x i := by
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
            (fun r _ hri ↦ by simp [hri])]
          simp
        have hj_sum : (∑ r : Fin n, ι (if r = j then σj (p i) else 0) * x r) =
            ι (σj (p i)) * x j := by
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
            (fun r _ hrj ↦ by simp [hrj])]
          simp
        rw [hi_sum, hj_sum]
      rw [hterm, hsub, hsum_split]
      simp only [map_add]
      abel
    have hdiff : (x j * x i) * ι X - x j * (x i * ι X) = 0 := sub_eq_zero.mpr (mul_assoc _ _ _)
    rw [hLHS, hRHS] at hdiff
    let fc : Polynomial k := C (c i j : k) * σi (lin j) - σj (lin i) * C (c i j : k)
    let f0 : Polynomial k := (C (c i j : k) * δi (p j) + C (q0 i j) * X +
      ∑ r : Fin n, C (qk i j r) * p r) - (σj (lin i) * C (q0 i j) + δj (p i))
    let fr : Fin n → Polynomial k := fun r ↦
      (C (qk i j r) * lin r + (if r = i then C (c i j : k) * σi (p j) else 0) +
        (if r = j then C (c i j : k) * δi (lin j) else 0)) -
      (σj (lin i) * C (qk i j r) + (if r = i then δj (lin i) else 0) +
        (if r = j then σj (p i) else 0))
    have hcomb : ι fc * (x i * x j) + ι f0 + ∑ r : Fin n, ι (fr r) * x r = 0 := by
      calc ι fc * (x i * x j) + ι f0 + ∑ r : Fin n, ι (fr r) * x r
          = (ι (C (c i j : k) * σi (lin j)) * (x i * x j) -
              ι (σj (lin i) * C (c i j : k)) * (x i * x j)) +
            (ι (C (c i j : k) * δi (p j) + C (q0 i j) * X + ∑ r : Fin n, C (qk i j r) * p r) -
              ι (σj (lin i) * C (q0 i j) + δj (p i))) +
            ∑ r : Fin n, (ι (C (qk i j r) * lin r +
                (if r = i then C (c i j : k) * σi (p j) else 0) +
                (if r = j then C (c i j : k) * δi (lin j) else 0)) * x r -
              ι (σj (lin i) * C (qk i j r) + (if r = i then δj (lin i) else 0) +
                (if r = j then σj (p i) else 0)) * x r) := by
              simp_rw [fc, f0, fr, map_sub, sub_mul]
        _ = 0 := by
              rw [Finset.sum_sub_distrib]
              rw [← hdiff]
              abel
    have hfc0 := (poly_mul_var_deg2_eq_svhd h hij fc f0 fr hcomb).1
    have hσeq : C (c i j : k) * (σi (lin j) - σj (lin i)) = 0 := by
      simpa [fc, mul_sub, mul_comm (σj (lin i))] using hfc0
    have hσdiff := (mul_eq_zero.mp hσeq).resolve_left (mt C_eq_zero.mp (c i j).ne_zero)
    have hc0 := congrArg (fun g : Polynomial k ↦ g.coeff 0) (sub_eq_zero.mp hσdiff)
    have hC_eval : ∀ r : k, polyAffineEndo (a i : k) (b i) (C r) = C r := fun r ↦ by
      rw [← Polynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
    have hC_eval_j : ∀ r : k, polyAffineEndo (a j : k) (b j) (C r) = C r := fun r ↦ by
      rw [← Polynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
    simp only [σi, σj, lin, map_add, map_mul, hC_eval, hC_eval_j, polyAffineEndo_X,
      coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, mul_zero, zero_add] at hc0
    linear_combination hc0
  intro r r'
  rcases lt_trichotomy r r' with hrr | rfl | hr'r
  · exact hlt hrr
  · rfl
  · exact (hlt hr'r).symm

/-- Conditions `(a)–(d)` of Table 2 (`n = 3`, `L1003–1012`) and Table 3 (`n : ℕ`, `L1315–1324`). -/
def IsSingleVarTableNValid {k : Type*} [Field k] (n : ℕ) (S : Finset (Fin n))
    (a : Fin n → kˣ) (b : Fin n → k) (p : Fin n → Polynomial k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k)
    (qk : Fin n → Fin n → Fin n → k) : Prop :=
  (∀ i j : Fin n, i < j → ∀ r : Fin n, qk i j r = 0) ∧
  ( ((∀ i : Fin n, (a i : k) = 1 ∧ b i = 0) ∧
      (((∀ i : Fin n, p i = 0) ∧ (∀ i j : Fin n, i < j → q0 i j = 0)) ∨
        (∀ i j : Fin n, i < j → c i j = 1)))
  ∨ ((∀ i : Fin n, (a i : k) = 1) ∧ (∃ l : Fin n, b l ≠ 0) ∧
      (((∃ cp : Fin n → k, ∀ i : Fin n, p i = C (cp i)) ∧
          (∀ i j : Fin n, i < j → c i j = 1)) ∨
        ((∀ i : Fin n, p i = 0) ∧ (∀ i j : Fin n, i < j → q0 i j = 0))))
  ∨ (S ≠ Finset.univ ∧
      (∀ r ∈ S, (a r : k) ≠ 1) ∧
      (∀ s : Fin n, s ∉ S → (a s : k) = 1 ∧ b s = 0) ∧
      (∀ s : Fin n, s ∉ S → p s = 0) ∧
      (∃ cp : Fin n → k, ∀ r ∈ S, p r = C (cp r) * (X + C (b r / ((a r : k) - 1)))) ∧
      (∀ i j : Fin n, i < j → c i j = 1 ∧ q0 i j = 0))
  ∨ ((∀ i : Fin n, (a i : k) ≠ 1 ∧ b i = 0) ∧
      (∃ cp : Fin n → k, ∀ i : Fin n, p i = C (cp i) * X) ∧
      (∀ i j : Fin n, i < j → c i j = 1 ∧ q0 i j = 0)) )

theorem isSingleVarTableNValid_def {k : Type*} [Field k] (n : ℕ) (S : Finset (Fin n))
    (a : Fin n → kˣ) (b : Fin n → k) (p : Fin n → Polynomial k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k)
    (qk : Fin n → Fin n → Fin n → k) :
    IsSingleVarTableNValid n S a b p c q0 qk =
      ((∀ i j : Fin n, i < j → ∀ r : Fin n, qk i j r = 0) ∧
      ( ((∀ i : Fin n, (a i : k) = 1 ∧ b i = 0) ∧
          (((∀ i : Fin n, p i = 0) ∧ (∀ i j : Fin n, i < j → q0 i j = 0)) ∨
            (∀ i j : Fin n, i < j → c i j = 1)))
      ∨ ((∀ i : Fin n, (a i : k) = 1) ∧ (∃ l : Fin n, b l ≠ 0) ∧
          (((∃ cp : Fin n → k, ∀ i : Fin n, p i = C (cp i)) ∧
              (∀ i j : Fin n, i < j → c i j = 1)) ∨
            ((∀ i : Fin n, p i = 0) ∧ (∀ i j : Fin n, i < j → q0 i j = 0))))
      ∨ (S ≠ Finset.univ ∧
          (∀ r ∈ S, (a r : k) ≠ 1) ∧
          (∀ s : Fin n, s ∉ S → (a s : k) = 1 ∧ b s = 0) ∧
          (∀ s : Fin n, s ∉ S → p s = 0) ∧
          (∃ cp : Fin n → k, ∀ r ∈ S, p r = C (cp r) * (X + C (b r / ((a r : k) - 1)))) ∧
          (∀ i j : Fin n, i < j → c i j = 1 ∧ q0 i j = 0))
      ∨ ((∀ i : Fin n, (a i : k) ≠ 1 ∧ b i = 0) ∧
          (∃ cp : Fin n → k, ∀ i : Fin n, p i = C (cp i) * X) ∧
          (∀ i j : Fin n, i < j → c i j = 1 ∧ q0 i j = 0)) )) := by
  rfl

theorem isSingleVarTableNValid_iff {k : Type*} [Field k] (n : ℕ) (S : Finset (Fin n))
    (a : Fin n → kˣ) (b : Fin n → k) (p : Fin n → Polynomial k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k)
    (qk : Fin n → Fin n → Fin n → k) :
    IsSingleVarTableNValid n S a b p c q0 qk ↔
      (∀ i j : Fin n, i < j → ∀ r : Fin n, qk i j r = 0) ∧
      ( ((∀ i : Fin n, (a i : k) = 1 ∧ b i = 0) ∧
          (((∀ i : Fin n, p i = 0) ∧ (∀ i j : Fin n, i < j → q0 i j = 0)) ∨
            (∀ i j : Fin n, i < j → c i j = 1)))
      ∨ ((∀ i : Fin n, (a i : k) = 1) ∧ (∃ l : Fin n, b l ≠ 0) ∧
          (((∃ cp : Fin n → k, ∀ i : Fin n, p i = C (cp i)) ∧
              (∀ i j : Fin n, i < j → c i j = 1)) ∨
            ((∀ i : Fin n, p i = 0) ∧ (∀ i j : Fin n, i < j → q0 i j = 0))))
      ∨ (S ≠ Finset.univ ∧
          (∀ r ∈ S, (a r : k) ≠ 1) ∧
          (∀ s : Fin n, s ∉ S → (a s : k) = 1 ∧ b s = 0) ∧
          (∀ s : Fin n, s ∉ S → p s = 0) ∧
          (∃ cp : Fin n → k, ∀ r ∈ S, p r = C (cp r) * (X + C (b r / ((a r : k) - 1)))) ∧
          (∀ i j : Fin n, i < j → c i j = 1 ∧ q0 i j = 0))
      ∨ ((∀ i : Fin n, (a i : k) ≠ 1 ∧ b i = 0) ∧
          (∃ cp : Fin n → k, ∀ i : Fin n, p i = C (cp i) * X) ∧
          (∀ i j : Fin n, i < j → c i j = 1 ∧ q0 i j = 0)) ) := by
  exact Iff.rfl

private lemma singleVarTableN_to_conds {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {S : Finset (Fin n)} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ht : IsSingleVarTableNValid n S a b p c q0 qk) :
    SingleVarNuTConds a b p c q0 qk ∧ SingleVarNuXConds a b p c q0 qk := by
  have hcompat := singleVar_b_a_compat_of_isSingleVarSkewPBW hs
  rw [isSingleVarTableNValid_iff] at ht
  rw [singleVarNuTConds_iff, singleVarNuXConds_iff]
  rcases ht with ⟨hqk0, hcases⟩
  have hvar_of : (∀ s i j : Fin n, i < j →
      ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j = 0) →
      SkewPBWVarAutoConds c q0 qk := fun hq0 ↦
    (skewPBWVarAutoConds_iff c q0 qk).mpr fun s i j hij ↦ by
      refine (skewPBWVarAutoSlice_iff c q0 qk s i j).mpr
        ⟨fun _ _ ↦ by simp [hqk0 i j hij s], ?_, ?_, fun l _ _ _ ↦ by simp [hqk0 i j hij l], ?_⟩
      · simp only [hqk0 i j hij i, mul_zero]
        rcases lt_trichotomy s j with hsj | rfl | hjs
        · rw [spbwVarW_of_lt hsj, hqk0 s j hsj s, zero_mul]
        · rw [spbwVarW_self, zero_mul]
        · rw [spbwVarW_of_gt hjs, hqk0 j s hjs s, mul_zero, zero_mul]
      · simp only [hqk0 i j hij j, mul_zero]
        rcases lt_trichotomy s i with hsi | rfl | his
        · rw [spbwVarW_of_lt hsi, hqk0 s i hsi s, zero_mul]
        · rw [spbwVarW_self, zero_mul]
        · rw [spbwVarW_of_gt his, hqk0 i s his s, mul_zero, zero_mul]
      · have hsum0 : (∑ l : Fin n, qk i j l * spbwVarW c qk s l) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [hqk0 i j hij l]
        have hwi0 : spbwVarW c qk s i = 0 := by
          rcases lt_trichotomy s i with hsi | rfl | his
          · rw [spbwVarW_of_lt hsi, hqk0 s i hsi s]
          · rw [spbwVarW_self]
          · rw [spbwVarW_of_gt his, hqk0 i s his s, mul_zero]
        have hwj0 : spbwVarW c qk s j = 0 := by
          rcases lt_trichotomy s j with hsj | rfl | hjs
          · rw [spbwVarW_of_lt hsj, hqk0 s j hsj s]
          · rw [spbwVarW_self]
          · rw [spbwVarW_of_gt hjs, hqk0 j s hjs s, mul_zero]
        simp [hsum0, hwi0, hwj0, hq0 s i j hij]
  have hspbwU_of_c1 : (∀ i j : Fin n, i < j → c i j = 1) →
      ∀ s r : Fin n, spbwVarU c s r = 1 := fun hc1 s r ↦ by
    rcases lt_trichotomy s r with hsr | rfl | hrs
    · rw [spbwVarU_of_lt hsr, hc1 s r hsr]
    · rw [spbwVarU_self]
    · rw [spbwVarU_of_gt hrs, hc1 r s hrs, inv_one]
  have hspbwW_zero : ∀ s r : Fin n, spbwVarW c qk s r = 0 := fun s r ↦ by
    rcases lt_trichotomy s r with hsr | rfl | hrs
    · rw [spbwVarW_of_lt hsr, hqk0 s r hsr s]
    · rw [spbwVarW_self]
    · rw [spbwVarW_of_gt hrs, hqk0 r s hrs s, mul_zero]
  have hAff1_zero : ∀ f : Polynomial k, (polyAffineEquiv (1 : kˣ) 0).symm f = f := fun f ↦ by
    have heq : (polyAffineEquiv (1 : kˣ) 0).symm.toAlgHom = polyAffineEndo (1 : k) 0 :=
      Polynomial.algHom_ext (by simp)
    change (polyAffineEquiv (1 : kˣ) 0).symm.toAlgHom f = _
    rw [heq, polyAffineEndo_one_zero, AlgHom.id_apply]
  have hC_symm : ∀ (u : kˣ) (v w : k), (polyAffineEquiv u v).symm (C w) = C w := fun u v w ↦ by
    rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_eq]
  have hshift_ode : ∀ (u : kˣ) (v w : k), (u : k) ≠ 1 →
      (C ((u : k) - 1) * X + C v) * derivative (C w * (X + C (v / ((u : k) - 1)))) =
        C ((u : k) - 1) * (C w * (X + C (v / ((u : k) - 1)))) := fun u v w hu ↦ by
    have hu0 : (u : k) - 1 ≠ 0 := sub_ne_zero.mpr hu
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_add, derivative_X,
      mul_one, add_zero]
    calc (C ((u : k) - 1) * X + C v) * C w
        = C w * (C ((u : k) - 1) * X + C (((u : k) - 1) * (v / ((u : k) - 1)))) := by
          rw [mul_div_cancel₀ v hu0, mul_comm]
      _ = C ((u : k) - 1) * (C w * (X + C (v / ((u : k) - 1)))) := by
          simp only [map_mul, mul_add]; ring
  have hshift_self : ∀ (u : kˣ) (v w : k), (u : k) ≠ 1 →
      (polyAffineEquiv u v).symm (C w * (X + C (v / ((u : k) - 1)))) =
        (u⁻¹ : kˣ) • (C w * (X + C (v / ((u : k) - 1)))) := fun u v w hu ↦ by
    have hu0 : (u : k) - 1 ≠ 0 := sub_ne_zero.mpr hu
    have hconst : -(((u⁻¹ : kˣ) : k) * v) + v / ((u : k) - 1) =
        ((u⁻¹ : kˣ) : k) * (v / ((u : k) - 1)) := by
      rw [Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero, hu0]
      ring
    rw [map_mul, map_add, polyAffineEquiv_symm_X, ← Polynomial.algebraMap_eq, AlgEquiv.commutes,
      AlgEquiv.commutes, Polynomial.algebraMap_eq, Units.smul_def, Polynomial.smul_eq_C_mul]
    calc C w * (C ((u⁻¹ : kˣ) : k) * (X - C v) + C (v / ((u : k) - 1)))
        = C w * (C ((u⁻¹ : kˣ) : k) * X +
            C (-(((u⁻¹ : kˣ) : k) * v) + v / ((u : k) - 1))) := by
          simp only [map_add, map_neg, map_mul]; ring
      _ = C w * (C ((u⁻¹ : kˣ) : k) * X + C (((u⁻¹ : kˣ) : k) * (v / ((u : k) - 1)))) := by
          rw [hconst]
      _ = C ((u⁻¹ : kˣ) : k) * (C w * (X + C (v / ((u : k) - 1)))) := by
          simp only [map_mul]; ring
  rcases hcases with ⟨hab, ⟨hp0, hq0⟩ | hc1⟩ |
      ⟨ha1, _, ⟨⟨cp, hcp⟩, hc1⟩ | ⟨hp0, hq0⟩⟩ |
      ⟨_, haS, haSc, hpSc, ⟨cp, hcp⟩, hcq⟩ |
      ⟨hab, ⟨cp, hcp⟩, hcq⟩
  · refine ⟨⟨fun i ↦ by simp [(hab i).1, (hab i).2, hp0 i],
        fun i j hij ↦ by simp [hp0, hq0 i j hij, hqk0 i j hij]⟩,
      ⟨fun s ↦ by simp [hp0 s],
       fun s r _ ↦ by simp [(hab s).1, (hab r).1],
       fun s r _ ↦ by simp [hp0 r, hspbwW_zero s r],
       hvar_of fun s i j hij ↦ by simp [hq0 i j hij]⟩⟩
  · have hau : ∀ i : Fin n, a i = 1 := fun i ↦ Units.ext (hab i).1
    have hassoc : ∀ {i j : Fin n}, i < j →
        derivative (derivative (p i)) * p j = derivative (derivative (p j)) * p i :=
      fun hij ↦ (singleVar_assoc_deriv_eq_of_one_zero hs hij (hab _).1 (hab _).2
        (hab _).1 (hab _).2 (congrArg Units.val (hc1 _ _ hij)) (hqk0 _ _ hij)).2
    refine ⟨⟨fun i ↦ by simp [(hab i).1, (hab i).2],
        fun i j hij ↦ by
          refine ⟨fun r _ _ ↦ by simp [hqk0 i j hij r], ?_, ?_, ?_⟩
          · simp [(hab i).1, (hab i).2, hc1 i j hij, hqk0 i j hij i, polyAffineEndo_one_zero]
          · simp [(hab j).1, (hab j).2, hc1 i j hij, hqk0 i j hij j, polyAffineEndo_one_zero]
          · rw [(hab i).1, (hab j).1, (hab i).2, (hab j).2, hc1 i j hij, Units.val_one,
              mul_one, sub_self, zero_mul, map_zero, zero_add, polyDividedDiff_one_zero,
              polyDividedDiff_one_zero]
            have hsum0 : (∑ r : Fin n, C (qk i j r) * derivative (p r)) = 0 :=
              Finset.sum_eq_zero fun r _ ↦ by simp [hqk0 i j hij r]
            rw [hsum0]
            simp only [C_1, one_mul, sub_zero, sub_self, zero_mul, add_zero]
            exact sub_eq_zero.mpr (hassoc hij)⟩,
      ⟨fun s ↦ by rw [hau s, (hab s).2, inv_one, one_smul, hAff1_zero],
       fun s r _ ↦ by simp [(hab s).1, (hab r).1],
       fun s r _ ↦ by
         rw [hspbwU_of_c1 hc1 s r, hspbwW_zero s r, hau s, (hab s).2, inv_one, one_smul,
           hAff1_zero]
         simp,
       hvar_of fun s i j hij ↦ by simp [hspbwU_of_c1 hc1]⟩⟩
  · have hau : ∀ i : Fin n, a i = 1 := fun i ↦ Units.ext (ha1 i)
    have hdp0 : ∀ i : Fin n, derivative (p i) = 0 := fun i ↦ by rw [hcp i, derivative_C]
    refine ⟨⟨fun i ↦ by simp [ha1 i, hcp i],
        fun i j hij ↦ by simp [ha1 i, ha1 j, hdp0, hc1 i j hij, hqk0 i j hij]⟩,
      ⟨fun s ↦ by rw [hau s, hcp s, hC_symm, inv_one, one_smul],
       fun s r _ ↦ by simp [ha1 s, ha1 r],
       fun s r _ ↦ by
         rw [hspbwU_of_c1 hc1 s r, hspbwW_zero s r, hcp r, hC_symm, hau s, inv_one]
         simp,
       hvar_of fun s i j hij ↦ by simp [hspbwU_of_c1 hc1]⟩⟩
  · refine ⟨⟨fun i ↦ by simp [ha1 i, hp0 i],
        fun i j hij ↦ by simp [hp0, hq0 i j hij, hqk0 i j hij]⟩,
      ⟨fun s ↦ by simp [hp0 s],
       fun s r _ ↦ by simp [ha1 s, ha1 r],
       fun s r _ ↦ by simp [hp0 r, hspbwW_zero s r],
       hvar_of fun s i j hij ↦ by simp [hq0 i j hij]⟩⟩
  · have hdp_const : ∀ m : Fin n, ∃ dm : k, derivative (p m) = C dm := fun m ↦ by
      by_cases hm : m ∈ S
      · exact ⟨cp m, by rw [hcp m hm]; simp⟩
      · exact ⟨0, by rw [hpSc m hm]; simp⟩
    have hc1 : ∀ i j : Fin n, i < j → c i j = 1 := fun i j hij ↦ (hcq i j hij).1
    have hq0 : ∀ i j : Fin n, i < j → q0 i j = 0 := fun i j hij ↦ (hcq i j hij).2
    refine ⟨⟨fun i ↦ by
          by_cases hi : i ∈ S
          · rw [hcp i hi]; exact hshift_ode (a i) (b i) (cp i) (haS i hi)
          · simp [(haSc i hi).1, (haSc i hi).2, hpSc i hi],
        fun i j hij ↦ by
          obtain ⟨di, hdi⟩ := hdp_const i
          obtain ⟨dj, hdj⟩ := hdp_const j
          have hsum0 : (∑ r : Fin n, C (qk i j r) * derivative (p r)) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by simp [hqk0 i j hij r]
          have hpi : polyAffineEndo (a j : k) (b j) (C di) = C di := by
            rw [← Polynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
          have hpj : polyAffineEndo (a i : k) (b i) (C dj) = C dj := by
            rw [← Polynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
          refine ⟨fun r _ _ ↦ by simp [hqk0 i j hij r], ?_, ?_, ?_⟩
          · simp [hqk0 i j hij i, hc1 i j hij, hdj, hpj]
          · simp [hqk0 i j hij j, hc1 i j hij, hdi, hpi]
          · simp [hq0 i j hij, hc1 i j hij, hdi, hdj, hsum0]⟩,
      ⟨fun s ↦ by
          by_cases hsS : s ∈ S
          · rw [hcp s hsS]; exact hshift_self (a s) (b s) (cp s) (haS s hsS)
          · rw [hpSc s hsS, smul_zero, map_zero],
       fun s r _ ↦ hcompat s r,
       fun s r _ ↦ by
          rw [hspbwU_of_c1 hc1 s r, hspbwW_zero s r, Units.val_one, one_smul, zero_mul, map_zero,
            zero_mul]
          by_cases hrS : r ∈ S
          · by_cases hsS : s ∈ S
            · have hr0 : (a r : k) - 1 ≠ 0 := sub_ne_zero.mpr (haS r hrS)
              have hs0 : (a s : k) - 1 ≠ 0 := sub_ne_zero.mpr (haS s hsS)
              have hdiv : b s / ((a s : k) - 1) = b r / ((a r : k) - 1) := by
                rw [div_eq_div_iff hs0 hr0]
                exact hcompat s r
              rw [hcp r hrS, ← hdiv, hshift_self (a s) (b s) (cp r) (haS s hsS), sub_self]
            · have has1 : a s = 1 := Units.ext (haSc s hsS).1
              rw [has1, (haSc s hsS).2, inv_one, one_smul, hAff1_zero, sub_self]
          · simp [hpSc r hrS],
       hvar_of fun s i j hij ↦ by simp [hq0 i j hij]⟩⟩
  · have hc1 : ∀ i j : Fin n, i < j → c i j = 1 := fun i j hij ↦ (hcq i j hij).1
    have hq0 : ∀ i j : Fin n, i < j → q0 i j = 0 := fun i j hij ↦ (hcq i j hij).2
    refine ⟨⟨fun i ↦ by
          rw [hcp i]
          simpa [(hab i).2] using hshift_ode (a i) 0 (cp i) (hab i).1,
        fun i j hij ↦ by
          have hdi : derivative (p i) = C (cp i) := by rw [hcp i]; simp
          have hdj : derivative (p j) = C (cp j) := by rw [hcp j]; simp
          have hsum0 : (∑ r : Fin n, C (qk i j r) * derivative (p r)) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by simp [hqk0 i j hij r]
          have hpi : polyAffineEndo (a j : k) (b j) (C (cp i)) = C (cp i) := by
            rw [← Polynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
          have hpj : polyAffineEndo (a i : k) (b i) (C (cp j)) = C (cp j) := by
            rw [← Polynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
          refine ⟨fun r _ _ ↦ by simp [hqk0 i j hij r], ?_, ?_, ?_⟩
          · simp [hqk0 i j hij i, hc1 i j hij, hdj, hpj]
          · simp [hqk0 i j hij j, hc1 i j hij, hdi, hpi]
          · simp [hq0 i j hij, hc1 i j hij, hdi, hdj, hsum0]⟩,
      ⟨fun s ↦ by
          rw [hcp s]
          simpa [(hab s).2] using hshift_self (a s) 0 (cp s) (hab s).1,
       fun s r _ ↦ by simp [(hab s).2, (hab r).2],
       fun s r _ ↦ by
         have hr1 := hshift_self (a s) (b s) (cp r) (hab s).1
         rw [(hab s).2, zero_div, map_zero, add_zero] at hr1
         rw [hspbwU_of_c1 hc1 s r, hspbwW_zero s r, Units.val_one, one_smul, hcp r, (hab s).2,
           hr1, sub_self, zero_mul, map_zero, zero_mul],
       hvar_of fun s i j hij ↦ by simp [hq0 i j hij]⟩⟩

/-- Lemma 3.6: in cases `(a)–(d)` of Table 3, `ν_t` and `ν_{x_s}`
simultaneously extend to commuting algebra automorphisms. -/
theorem singleVarTableN_auto_and_comm {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {S : Finset (Fin n)} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ht : IsSingleVarTableNValid n S a b p c q0 qk) :
    ∃ (νt : A ≃ₐ[k] A) (νx : Fin n → (A ≃ₐ[k] A)),
      (∀ f : Polynomial k, νt (ι f) = ι f) ∧
      (∀ i : Fin n, νt (x i) = (a i : k) • x i + ι (derivative (p i))) ∧
      (∀ (s : Fin n) (f : Polynomial k),
        νx s (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f)) ∧
      (∀ s : Fin n, νx s (x s) = x s) ∧
      (∀ s j : Fin n, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
      (∀ s i : Fin n, i < s →
        νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
          algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) ∧
      (∀ (s : Fin n) (y : A), νt (νx s y) = νx s (νt y)) ∧
      (∀ (r s : Fin n) (y : A), νx r (νx s y) = νx s (νx r y)) :=
  let ⟨hT, hX⟩ := singleVarTableN_to_conds hs ht
  singleVar_auto_of_conds hs hT hX

/-- Theorem 3.7: any `n`-generator single-variable skew PBW extension
over a characteristic-zero field satisfying one of the cases `(a)–(d)` of Table 3 is
differentially smooth. -/
theorem singleVarTableN_isDifferentiallySmooth {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : Polynomial k →ₐ[k] A} {n : ℕ} {S : Finset (Fin n)} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ht : IsSingleVarTableNValid n S a b p c q0 qk) :
    IsDifferentiallySmooth k A := by
  obtain ⟨hT, hX⟩ := singleVarTableN_to_conds hs ht
  exact singleVar_isDifferentiallySmooth_of_conds hs hT hX
    (fun i j s hij _ _ ↦ (isSingleVarTableNValid_iff n S a b p c q0 qk).mp ht |>.1 i j hij s)

/-- Proposition 3.4: 3-generator Table 2 specialization of
`singleVarTableN_auto_and_comm`. -/
theorem singleVar3_table2_auto_and_comm {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {S : Finset (Fin 3)} {x : Fin 3 → A}
    {h : IsSkewPBWExtension ι.toRingHom 3 x} {a : Fin 3 → kˣ} {b : Fin 3 → k}
    {p : Fin 3 → Polynomial k} {c : Fin 3 → Fin 3 → kˣ} {q0 : Fin 3 → Fin 3 → k}
    {qk : Fin 3 → Fin 3 → Fin 3 → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ht : IsSingleVarTableNValid 3 S a b p c q0 qk) :
    ∃ (νt : A ≃ₐ[k] A) (νx : Fin 3 → (A ≃ₐ[k] A)),
      (∀ f : Polynomial k, νt (ι f) = ι f) ∧
      (∀ i : Fin 3, νt (x i) = (a i : k) • x i + ι (derivative (p i))) ∧
      (∀ (s : Fin 3) (f : Polynomial k),
        νx s (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f)) ∧
      (∀ s : Fin 3, νx s (x s) = x s) ∧
      (∀ s j : Fin 3, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
      (∀ s i : Fin 3, i < s →
        νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
          algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) ∧
      (∀ (s : Fin 3) (y : A), νt (νx s y) = νx s (νt y)) ∧
      (∀ (r s : Fin 3) (y : A), νx r (νx s y) = νx s (νx r y)) :=
  singleVarTableN_auto_and_comm hs ht

/-- Theorem 3.5: 3-generator Table 2 specialization of
`singleVarTableN_isDifferentiallySmooth`. -/
theorem singleVar3_table2_isDifferentiallySmooth {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : Polynomial k →ₐ[k] A} {S : Finset (Fin 3)} {x : Fin 3 → A}
    {h : IsSkewPBWExtension ι.toRingHom 3 x} {a : Fin 3 → kˣ} {b : Fin 3 → k}
    {p : Fin 3 → Polynomial k} {c : Fin 3 → Fin 3 → kˣ} {q0 : Fin 3 → Fin 3 → k}
    {qk : Fin 3 → Fin 3 → Fin 3 → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ht : IsSingleVarTableNValid 3 S a b p c q0 qk) :
    IsDifferentiallySmooth k A :=
  singleVarTableN_isDifferentiallySmooth hs ht

end TableN

section Remark38

/-- Remark 3.8 (`L1461–1463`): rescaling a dual-form pair `(ωs, ωbars)` by arbitrary unit factors
`u m i ∈ kˣ` and `(u (n - m) i)⁻¹` preserves both dual-form expansions and hence preserves
integrability and finite-projectiveness via `integrable_of_dualFormPairs`. -/
theorem dualFormPairs_rescale_units {k A Ω : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} (hn : HasDimension 𝒜 n)
    {ω : Ω} (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ}
    (ωs : ∀ m : ℕ, Fin N → 𝒜 m) (ωbars : ∀ m : ℕ, Fin N → 𝒜 m)
    (hsum1 : ∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs m i).1 * ι (piVolume hω ⟨(ωbars (n - m) i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars (n - m) i).2 x.2⟩)) = x.1)
    (hsum2 : ∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs (n - m) i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs (n - m) i).2⟩)) *
          (ωbars m i).1) = x.1)
    (u : ℕ → Fin N → kˣ) :
    let ωs' : ∀ m : ℕ, Fin N → 𝒜 m := fun m i ↦
      ⟨(u m i : k) • (ωs m i).1, (𝒜 m).smul_mem _ (ωs m i).2⟩
    let ωbars' : ∀ m : ℕ, Fin N → 𝒜 m := fun m i ↦
      if _ : m ≤ n then
        ⟨(((u (n - m) i)⁻¹ : kˣ) : k) • (ωbars m i).1, (𝒜 m).smul_mem _ (ωbars m i).2⟩
      else ωbars m i
    (∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs' m i).1 * ι (piVolume hω ⟨(ωbars' (n - m) i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars' (n - m) i).2 x.2⟩)) = x.1) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs' (n - m) i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs' (n - m) i).2⟩)) *
          (ωbars' m i).1) = x.1) ∧
    IsIntegrable hc n ∧
    ∀ m : ℕ,
      Module.Finite Aᵐᵒᵖ (RightDegreePiece hc m) ∧
      Module.Projective Aᵐᵒᵖ (RightDegreePiece hc m) ∧
      Module.Finite A (LeftDegreePiece hc m) ∧
      Module.Projective A (LeftDegreePiece hc m) := by
  intro ωs' ωbars'
  have hsum1' : ∀ (m : ℕ), 1 ≤ m → ∀ (hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs' m i).1 * ι (piVolume hω ⟨(ωbars' (n - m) i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars' (n - m) i).2 x.2⟩)) = x.1 := by
    intro m hm1 hmn x
    have hle : n - m ≤ n := Nat.sub_le n m
    have hnn : n - (n - m) = m := by omega
    calc (∑ i : Fin N, (ωs' m i).1 * ι (piVolume hω ⟨(ωbars' (n - m) i).1 * x.1, by
          have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
          rw [hdeg]; exact SetLike.mul_mem_graded (ωbars' (n - m) i).2 x.2⟩))
        = ∑ i : Fin N, (ωs m i).1 * ι (piVolume hω ⟨(ωbars (n - m) i).1 * x.1, by
            have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
            rw [hdeg]; exact SetLike.mul_mem_graded (ωbars (n - m) i).2 x.2⟩) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hbar : (ωbars' (n - m) i).1 = (((u m i)⁻¹ : kˣ) : k) • (ωbars (n - m) i).1 := by
            dsimp only [ωbars']
            simp only [hle, ↓reduceDIte, hnn]
          have hmem_orig : (ωbars (n - m) i).1 * x.1 ∈ 𝒜 n := by
            have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
            rw [hdeg]; exact SetLike.mul_mem_graded (ωbars (n - m) i).2 x.2
          have hmem_scaled : (ωbars' (n - m) i).1 * x.1 ∈ 𝒜 n := by
            have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
            rw [hdeg]; exact SetLike.mul_mem_graded (ωbars' (n - m) i).2 x.2
          have hsub : (⟨(ωbars' (n - m) i).1 * x.1, hmem_scaled⟩ : 𝒜 n) =
              (((u m i)⁻¹ : kˣ) : k) • (⟨(ωbars (n - m) i).1 * x.1, hmem_orig⟩ : 𝒜 n) := by
            apply Subtype.ext
            dsimp only
            rw [hbar, SetLike.val_smul, Algebra.smul_mul_assoc]
          rw [hsub, piVolume_smul, map_smul]
          dsimp only [ωs']
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← Units.val_mul,
            mul_inv_cancel, Units.val_one, one_smul]
      _ = x.1 := hsum1 m hm1 hmn x
  have hsum2' : ∀ (m : ℕ), 1 ≤ m → ∀ (hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs' (n - m) i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs' (n - m) i).2⟩)) *
          (ωbars' m i).1) = x.1 := by
    intro m hm1 hmn x
    have hle : m ≤ n := hmn.le
    calc (∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs' (n - m) i).1, by
          have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
          rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs' (n - m) i).2⟩)) *
            (ωbars' m i).1)
        = ∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs (n - m) i).1, by
            have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
            rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs (n - m) i).2⟩)) *
              (ωbars m i).1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hbar : (ωbars' m i).1 = (((u (n - m) i)⁻¹ : kˣ) : k) • (ωbars m i).1 := by
            dsimp only [ωbars']
            simp only [hle, ↓reduceDIte]
          have hmem_orig : x.1 * (ωs (n - m) i).1 ∈ 𝒜 n := by
            have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
            rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs (n - m) i).2
          have hmem_scaled : x.1 * (ωs' (n - m) i).1 ∈ 𝒜 n := by
            have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
            rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs' (n - m) i).2
          have hsub : (⟨x.1 * (ωs' (n - m) i).1, hmem_scaled⟩ : 𝒜 n) =
              (u (n - m) i : k) • (⟨x.1 * (ωs (n - m) i).1, hmem_orig⟩ : 𝒜 n) := by
            apply Subtype.ext
            dsimp only [ωs']
            rw [SetLike.val_smul, Algebra.mul_smul_comm]
          rw [hsub, piVolume_smul, map_smul, map_smul, hbar, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            one_smul]
      _ = x.1 := hsum2 m hm1 hmn x
  exact ⟨hsum1', hsum2', integrable_of_dualFormPairs hc hn hω ωs' ωbars' hsum1' hsum2'⟩

/-- Remark 3.8 non-uniqueness witness: when `2 ≠ 0` in `k` (in particular `[CharZero k]`) and
some `ωs m i` is nonzero, sign negation `u _ _ := -1` yields a distinct pair `(ωs', ωbars')`
satisfying `integrable_of_dualFormPairs`. -/
theorem dualFormPairs_nonunique_of_ne_zero {k A Ω : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ}
    (hn : HasDimension 𝒜 n) {ω : Ω} (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ}
    (ωs : ∀ m : ℕ, Fin N → 𝒜 m) (ωbars : ∀ m : ℕ, Fin N → 𝒜 m)
    (hsum1 : ∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs m i).1 * ι (piVolume hω ⟨(ωbars (n - m) i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars (n - m) i).2 x.2⟩)) = x.1)
    (hsum2 : ∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs (n - m) i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs (n - m) i).2⟩)) *
          (ωbars m i).1) = x.1)
    {m₀ : ℕ} {i₀ : Fin N} (hne : ωs m₀ i₀ ≠ 0) :
    ∃ (ωs' ωbars' : ∀ m : ℕ, Fin N → 𝒜 m),
      (∃ m i, ωs' m i ≠ ωs m i) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
        (∑ i : Fin N, (ωs' m i).1 * ι (piVolume hω ⟨(ωbars' (n - m) i).1 * x.1, by
          have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
          rw [hdeg]; exact SetLike.mul_mem_graded (ωbars' (n - m) i).2 x.2⟩)) = x.1) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
        (∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs' (n - m) i).1, by
          have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
          rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs' (n - m) i).2⟩)) *
            (ωbars' m i).1) = x.1) := by
  let u : ℕ → Fin N → kˣ := fun _ _ ↦ -1
  let ωs' : ∀ m : ℕ, Fin N → 𝒜 m := fun m i ↦
    ⟨(u m i : k) • (ωs m i).1, (𝒜 m).smul_mem _ (ωs m i).2⟩
  let ωbars' : ∀ m : ℕ, Fin N → 𝒜 m := fun m i ↦
    if _ : m ≤ n then
      ⟨(((u (n - m) i)⁻¹ : kˣ) : k) • (ωbars m i).1, (𝒜 m).smul_mem _ (ωbars m i).2⟩
    else ωbars m i
  have hres := dualFormPairs_rescale_units hc hn hω ωs ωbars hsum1 hsum2 u
  refine ⟨ωs', ωbars', ⟨m₀, i₀, fun heq ↦ ?_⟩, hres.1, hres.2.1⟩
  have hval : (ωs' m₀ i₀).1 = (ωs m₀ i₀).1 := congrArg Subtype.val heq
  change ((-1 : k) • (ωs m₀ i₀).1) = (ωs m₀ i₀).1 at hval
  rw [neg_smul, one_smul] at hval
  have h2 : (2 : k) • (ωs m₀ i₀).1 = 0 := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
    conv_lhs => arg 1; rw [← hval]
    exact neg_add_cancel _
  have h0 : (ωs m₀ i₀).1 = 0 := by
    have hinv := congrArg (fun z : Ω ↦ (2⁻¹ : k) • z) h2
    simpa [smul_smul] using hinv
  exact hne (Subtype.ext h0)

end Remark38

end Papers.arxiv_2409_18947

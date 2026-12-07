module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mallick, Alexei Andreanov, "Flat
   bands in tight-binding lattices with anisotropic potentials", arXiv:2409.11336 (v2),
   https://arxiv.org/abs/2409.11336, DOI: https://doi.org/10.1103/PhysRevB.111.014201. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2409_11336.BravaisModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Anti-$\mathcal{PT}$ Symmetry and $E = 0$ Flat Bands on Bravais Lattices

Formalizes the real-space and momentum-space anti-$\mathcal{PT}$ symmetry analysis and proves
the existence of an exact $E(\vec{k}) = 0$ flat band across all momenta $\vec{k}$ for tight-binding
Hamiltonians on $d$-dimensional Bravais lattices with odd-step hoppings, odd anisotropic
potentials, and an odd number $L = 2M + 1$ of equipotential layers.

## Main declarations

* `Papers.arxiv_2409_11336.IsOddPotential`: Oddness $V(-z) = -V(z)$ of the anisotropic potential.
* `Papers.arxiv_2409_11336.IsAntiPTHopping`: Hopping constraint
  $[t(-\vec{l})]^* = -(-1)^{l_z} t(\vec{l})$.
* `Papers.arxiv_2409_11336.isAntiPTHopping_iff_odd_step`: Under Hermiticity, anti-$\mathcal{PT}$
  hopping holds iff every active hopping step $l_z = z(\vec{l})$ is odd ($l_z = 2m + 1$).
* `Papers.arxiv_2409_11336.no_equipotential_hopping`: Prohibition of equipotential hoppings
  ($l_z \neq 0$) in anti-$\mathcal{PT}$ symmetric Hermitian models.
* `Papers.arxiv_2409_11336.antiPT_anticommute_iff`: Equivalence between real-space
  anticommutation $\mathcal{R}\mathcal{H}\mathcal{R}^{-1} = -\mathcal{H}$ and oddness of $V$ and
  $l_z$.
* `Papers.arxiv_2409_11336.blochMatrix_isHermitian`: Hermiticity of the momentum-space Bloch
  Hamiltonian $\mathcal{H}(\vec{k})$.
* `Papers.arxiv_2409_11336.blochMatrix_antiPT_conj`,
  `Papers.arxiv_2409_11336.blochMatrix_antiPT_mulVec`: Momentum-space anti-$\mathcal{PT}$
  symmetry $\mathcal{R}_{\vec{k}}\mathcal{H}(\vec{k}) = -\mathcal{H}(\vec{k})\mathcal{R}_{\vec{k}}$.
* `Papers.arxiv_2409_11336.blochMatrix_eigenpair_neg`: Spectral pairing
  $(E(\vec{k}), -E(\vec{k}))$ of Bloch eigenvalues.
* `Papers.arxiv_2409_11336.blochMatrix_det_eq_zero`,
  `Papers.arxiv_2409_11336.exists_zero_eigenvalue_blochMatrix`,
  `Papers.arxiv_2409_11336.exists_zero_mode_blochMatrix`: Guaranteed $E(\vec{k}) = 0$ flat band
  at every momentum $\vec{k} \in \mathbb{R}^{d-1}$ for every odd slab size $L = 2M + 1$.

## Source correspondence

* Section III (`sec:anti_symmtry`), Eqs. `(5)`–`(8)` (`eq:anti_symmtry_con`, `eq:odd_pot`,
  `eq:hopping_restrict`), and Appendix A (`app:general_lattice`), Eq. `(A6)` (`appeq:hopp_cond`)
  in `aa_fb_2_Jan_2025.tex` (`arXiv:2409.11336v2`).
-/

namespace Papers.arxiv_2409_11336

open Complex Finset Matrix

public section

/-- Oddness condition $V(-z) = -V(z)$ for the anisotropic on-site potential. -/
@[expose] def IsOddPotential (V : ℤ → ℝ) : Prop :=
  ∀ z : ℤ, V (-z) = -V z

lemma isOddPotential_zero {V : ℤ → ℝ} (hV : IsOddPotential V) : V 0 = 0 := by
  have h := hV 0
  simp at h
  linarith

/-- Anti-$\mathcal{PT}$ hopping constraint $[t(-\vec{l})]^* = -(-1)^{l_z} t(\vec{l})$ where
$l_z = z(\vec{l})$. -/
@[expose] def IsAntiPTHopping {d : ℕ} (α : Fin d → ℤ) (t : (Fin d → ℤ) →₀ ℂ) : Prop :=
  ∀ l : Fin d → ℤ, star (t (-l)) = -((-1 : ℂ) ^ zCoord α l) * t l

private lemma neg_one_zpow_two_mul (k : ℤ) : ((-1 : ℂ) ^ (2 * k)) = 1 := by
  have hbase : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
  rw [_root_.zpow_mul, hbase, _root_.one_zpow]

private lemma neg_one_zpow_eq_neg_one_iff (m : ℤ) :
    ((-1 : ℂ) ^ m) = -1 ↔ Odd m := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk2 : k + k = 2 * k := (two_mul k).symm
    have hev : ¬ Odd (2 * k) := Int.not_odd_iff_even.mpr ⟨k, two_mul k⟩
    rw [hk2, neg_one_zpow_two_mul]
    simp only [hev, iff_false]
    norm_num
  · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [_root_.zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_two_mul, _root_.zpow_one]
    simp [hodd]

/-- Combined with Hermiticity $[t(-\vec{l})]^* = t(\vec{l})$, the anti-$\mathcal{PT}$ hopping
constraint holds if and only if every active hopping vector $\vec{l} \in \mathrm{supp}(t)$ has an
odd longitudinal step $l_z = z(\vec{l}) = 2m + 1$. -/
theorem isAntiPTHopping_iff_odd_step {d : ℕ} {α : Fin d → ℤ} {t : (Fin d → ℤ) →₀ ℂ}
    (hherm : IsHermitianHopping t) :
    IsAntiPTHopping α t ↔ ∀ l ∈ t.support, Odd (zCoord α l) := by
  constructor
  · intro hanti l hl
    have h1 := hherm l
    have h2 := hanti l
    have ht : t l ≠ 0 := Finsupp.mem_support_iff.mp hl
    have h3 : ((-1 : ℂ) ^ zCoord α l) * t l = (-1 : ℂ) * t l := by
      calc
        ((-1 : ℂ) ^ zCoord α l) * t l = -(-((-1 : ℂ) ^ zCoord α l) * t l) := by ring
        _ = -star (t (-l)) := by rw [← h2]
        _ = -t l := by rw [h1]
        _ = (-1 : ℂ) * t l := by ring
    have hpow : ((-1 : ℂ) ^ zCoord α l) = -1 := mul_right_cancel₀ ht h3
    exact (neg_one_zpow_eq_neg_one_iff (zCoord α l)).mp hpow
  · intro hodd l
    rw [hherm l]
    by_cases hl : l ∈ t.support
    · have hpow : ((-1 : ℂ) ^ zCoord α l) = -1 :=
        (neg_one_zpow_eq_neg_one_iff (zCoord α l)).mpr (hodd l hl)
      rw [hpow]
      ring
    · have ht0 : t l = 0 := Finsupp.notMem_support_iff.mp hl
      simp [ht0]

/-- In a Hermitian anti-$\mathcal{PT}$ symmetric model, no equipotential hoppings ($l_z = 0$) are
permitted. -/
theorem no_equipotential_hopping {d : ℕ} {α : Fin d → ℤ} {t : (Fin d → ℤ) →₀ ℂ}
    (hherm : IsHermitianHopping t) (hanti : IsAntiPTHopping α t)
    {l : Fin d → ℤ} (hl : l ∈ t.support) :
    zCoord α l ≠ 0 := by
  have hodd := (isAntiPTHopping_iff_odd_step hherm).mp hanti l hl
  intro hz
  rw [hz] at hodd
  exact Int.not_odd_zero hodd

private lemma support_neg_mem_iff {d : ℕ} {t : (Fin d → ℤ) →₀ ℂ}
    (hherm : IsHermitianHopping t) (l : Fin d → ℤ) :
    -l ∈ t.support ↔ l ∈ t.support := by
  simp only [Finsupp.mem_support_iff, ne_eq]
  have h : t (-l) = star (t l) := by
    simpa using congr_arg star (hherm l)
  constructor
  · intro hneg hzero
    apply hneg
    rw [h, hzero, star_zero]
  · intro hl hnegzero
    apply hl
    rw [← hherm l, hnegzero, star_zero]

/-- Sufficiency: if $V(-z) = -V(z)$ and $[t(-\vec{l})]^* = -(-1)^{l_z} t(\vec{l})$ (with
symmetric hopping support), then the real-space Hamiltonian anticommutes with
$\mathcal{R} = \mathcal{T}\mathcal{P}$. -/
theorem antiPT_anticommute_of_odd {d : ℕ} {α : Fin d → ℤ} {V : ℤ → ℝ}
    {t : (Fin d → ℤ) →₀ ℂ} (hV : IsOddPotential V) (hanti : IsAntiPTHopping α t)
    (hsymm : ∀ l, -l ∈ t.support ↔ l ∈ t.support)
    (ψ : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    antiPTOp α (bravaisHamiltonianOp α V t ψ) n =
      -bravaisHamiltonianOp α V t (antiPTOp α ψ) n := by
  have hsum :
      (∑ l ∈ t.support, star (t l * ψ (-n + l))) =
        ∑ l ∈ t.support, star (t (-l)) * star (ψ (-n - l)) := by
    refine Finset.sum_nbij (fun l => -l) ?_ ?_ ?_ ?_
    · intro l hl
      exact (hsymm l).mpr hl
    · intro l₁ _ l₂ _ h
      exact neg_injective h
    · intro l hl
      exact ⟨-l, (hsymm l).mpr hl, neg_neg l⟩
    · intro l _
      simp [star_mul, sub_eq_add_neg, mul_comm]
  simp only [antiPTOp_apply, bravaisHamiltonianOp_apply, zCoord_neg, star_sub, star_sum,
    hV (zCoord α n), ofReal_neg]
  rw [hsum, star_mul, Complex.star_def, map_neg, Complex.conj_ofReal, mul_sub,
    Finset.mul_sum t.support _ _]
  have hterm : ∀ l ∈ t.support,
      ((-1 : ℂ) ^ zCoord α n) * (star (t (-l)) * star (ψ (-n - l))) =
        -(t l * (((-1 : ℂ) ^ zCoord α (n + l)) * star (ψ (-(n + l))))) := by
    intro l _
    have htl : star (t (-l)) = -((-1 : ℂ) ^ zCoord α l) * t l := hanti l
    have hznl : zCoord α (n + l) = zCoord α n + zCoord α l := zCoord_add α n l
    have hpow : ((-1 : ℂ) ^ zCoord α (n + l)) =
        ((-1 : ℂ) ^ zCoord α n) * ((-1 : ℂ) ^ zCoord α l) := by
      rw [hznl, _root_.zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hpsi : -n - l = -(n + l) := by abel
    rw [htl, hpow, hpsi]
    ring
  simp only [Complex.star_def] at hterm
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  ring

private noncomputable def siteDelta {d : ℕ} (x y : Fin d → ℤ) : ℂ :=
  if y = x then 1 else 0

private lemma siteDelta_self {d : ℕ} (x : Fin d → ℤ) : siteDelta x x = 1 := by
  simp [siteDelta]

private lemma siteDelta_of_ne {d : ℕ} {x y : Fin d → ℤ} (h : y ≠ x) : siteDelta x y = 0 := by
  simp [siteDelta, h]

/-- Necessity: if a Hermitian tight-binding Hamiltonian without self-hopping ($t(\vec{0}) = 0$)
anticommutes with $\mathcal{R} = \mathcal{T}\mathcal{P}$ and $z(\vec{n})$ hits $1$, then $V$ is
odd and every active hopping has an odd step $l_z = 2m + 1$. -/
theorem odd_potential_and_hopping_of_antiPT_anticommute {d : ℕ} {α : Fin d → ℤ}
    {V : ℤ → ℝ} {t : (Fin d → ℤ) →₀ ℂ} (hherm : IsHermitianHopping t)
    (ht0 : t 0 = 0) (hsurj : ∃ n₀ : Fin d → ℤ, zCoord α n₀ = 1)
    (hantiOp : ∀ (ψ : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ),
      antiPTOp α (bravaisHamiltonianOp α V t ψ) n =
        -bravaisHamiltonianOp α V t (antiPTOp α ψ) n) :
    IsOddPotential V ∧ IsAntiPTHopping α t := by
  have hhop : IsAntiPTHopping α t := by
    intro l
    by_cases hl0 : l = 0
    · subst hl0
      simp [ht0]
    · have hl0' : -l ≠ 0 := neg_ne_zero.mpr hl0
      have h1 := hantiOp (siteDelta (-l)) 0
      have hsumL : (∑ m ∈ t.support, t m * siteDelta (-l) (0 + m)) = t (-l) := by
        by_cases hls : -l ∈ t.support
        · rw [Finset.sum_eq_single (-l)]
          · simp [siteDelta_self]
          · intro b _ hb
            simp [siteDelta_of_ne hb]
          · intro habs
            exact False.elim (habs hls)
        · have htl : t (-l) = 0 := Finsupp.notMem_support_iff.mp hls
          rw [htl]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hb0 : b ≠ -l := fun h => hls (h ▸ hb)
          simp [siteDelta_of_ne hb0]
      have hsumR : (∑ m ∈ t.support, t m * antiPTOp α (siteDelta (-l)) (0 + m)) =
          t l * ((-1 : ℂ) ^ zCoord α l) := by
        by_cases hls : l ∈ t.support
        · rw [Finset.sum_eq_single l]
          · simp [antiPTOp_apply, siteDelta_self]
          · intro b _ hb
            have hnb : -b ≠ -l := fun h => hb (neg_injective h)
            simp [antiPTOp_apply, siteDelta_of_ne hnb]
          · intro habs
            exact False.elim (habs hls)
        · have htl : t l = 0 := Finsupp.notMem_support_iff.mp hls
          rw [htl, zero_mul]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hb0 : b ≠ l := fun h => hls (h ▸ hb)
          have hnb : -b ≠ -l := fun h => hb0 (neg_injective h)
          simp [antiPTOp_apply, siteDelta_of_ne hnb]
      rw [antiPTOp_apply, bravaisHamiltonianOp_apply, bravaisHamiltonianOp_apply,
        antiPTOp_apply] at h1
      simp only [neg_zero, zCoord_zero, _root_.zpow_zero, one_mul] at h1
      rw [hsumL, hsumR] at h1
      simp only [siteDelta_of_ne (Ne.symm hl0'), mul_zero, star_zero, zero_sub, star_neg] at h1
      have h1' : star (t (-l)) = -(t l * ((-1 : ℂ) ^ zCoord α l)) := neg_injective h1
      calc
        star (t (-l)) = -(t l * ((-1 : ℂ) ^ zCoord α l)) := h1'
        _ = -((-1 : ℂ) ^ zCoord α l) * t l := by ring
  refine ⟨?_, hhop⟩
  intro z
  rcases hsurj with ⟨n₀, hn₀⟩
  let n : Fin d → ℤ := fun j => z * n₀ j
  have hzn : zCoord α n = z := by
    calc
      zCoord α n = ∑ j : Fin d, α j * (z * n₀ j) := rfl
      _ = z * ∑ j : Fin d, α j * n₀ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = z := by rw [← zCoord_def, hn₀, mul_one]
  have hodd := (isAntiPTHopping_iff_odd_step hherm).mp hhop
  have hno0 : ∀ m ∈ t.support, m ≠ 0 := by
    intro m hm hm0
    have ho := hodd m hm
    rw [hm0, zCoord_zero] at ho
    exact Int.not_odd_zero ho
  have h1 := hantiOp (siteDelta (-n)) n
  have hsumL : (∑ m ∈ t.support, t m * siteDelta (-n) (-n + m)) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : -n + m ≠ -n := by
      intro heq
      apply hno0 m hm
      have : -n + m = -n + 0 := by simpa using heq
      exact add_left_cancel this
    simp [siteDelta_of_ne hm0]
  have hsumR : (∑ m ∈ t.support, t m * antiPTOp α (siteDelta (-n)) (n + m)) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : -m + -n ≠ -n := by
      intro heq
      apply hno0 m hm
      have hmn : -m + -n = 0 + -n := by simpa using heq
      exact neg_injective (add_right_cancel hmn)
    simp [antiPTOp_apply, siteDelta_of_ne hm0]
  rw [antiPTOp_apply, bravaisHamiltonianOp_apply, bravaisHamiltonianOp_apply,
    antiPTOp_apply] at h1
  simp only [zCoord_neg] at h1
  rw [hsumL, hsumR] at h1
  simp only [siteDelta_self, mul_one, sub_zero, Complex.star_def, Complex.conj_ofReal,
    star_one, hzn] at h1
  have hne : ((-1 : ℂ) ^ z) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hcast : (V (-z) : ℂ) = (-V z : ℂ) := by
    apply mul_left_cancel₀ hne
    calc
      ((-1 : ℂ) ^ z) * (V (-z) : ℂ) = -((V z : ℂ) * ((-1 : ℂ) ^ z)) := h1
      _ = ((-1 : ℂ) ^ z) * (-V z : ℂ) := by ring
  exact Complex.ofReal_injective (by simpa using hcast)

/-- Full characterization: a Hermitian tight-binding Hamiltonian on $\mathbb{Z}^d$ with
$t(\vec{0}) = 0$ and $z(\vec{n}_0) = 1$ anticommutes with $\mathcal{R} = \mathcal{T}\mathcal{P}$
if and only if $V(-z) = -V(z)$ and every active hopping step $l_z$ is odd. -/
theorem antiPT_anticommute_iff {d : ℕ} {α : Fin d → ℤ} {V : ℤ → ℝ}
    {t : (Fin d → ℤ) →₀ ℂ} (hherm : IsHermitianHopping t)
    (ht0 : t 0 = 0) (hsurj : ∃ n₀ : Fin d → ℤ, zCoord α n₀ = 1) :
    (∀ (ψ : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ),
      antiPTOp α (bravaisHamiltonianOp α V t ψ) n =
        -bravaisHamiltonianOp α V t (antiPTOp α ψ) n) ↔
      IsOddPotential V ∧ ∀ l ∈ t.support, Odd (zCoord α l) := by
  constructor
  · intro hanti
    rcases odd_potential_and_hopping_of_antiPT_anticommute hherm ht0 hsurj hanti with ⟨hV, hhop⟩
    exact ⟨hV, (isAntiPTHopping_iff_odd_step hherm).mp hhop⟩
  · rintro ⟨hV, hodd⟩
    have hhop := (isAntiPTHopping_iff_odd_step hherm).mpr hodd
    exact antiPT_anticommute_of_odd hV hhop (support_neg_mem_iff hherm)

/-- Reflection $z \mapsto -z$ on the symmetric odd slab $z \in [-M, M]$. -/
@[expose] def negSlab {M : ℕ} (z : SlabIndex M) : SlabIndex M :=
  ⟨-z.1, by
    have hz := Finset.mem_Icc.mp z.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

@[simp]
lemma negSlab_val {M : ℕ} (z : SlabIndex M) : (negSlab z).1 = -z.1 := rfl

@[simp]
lemma negSlab_negSlab {M : ℕ} (z : SlabIndex M) : negSlab (negSlab z) = z := by
  ext
  simp

lemma negSlab_eq_iff {M : ℕ} (z z' : SlabIndex M) : negSlab z = z' ↔ z = negSlab z' := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

/-- Unitary slab parity matrix $S_{z, z'} = (-1)^z \delta_{z', -z}$ on $z \in [-M, M]$. -/
@[expose] noncomputable def slabParityMatrix (M : ℕ) :
    Matrix (SlabIndex M) (SlabIndex M) ℂ :=
  Matrix.of fun z z' => if z' = negSlab z then ((-1 : ℂ) ^ z.1) else 0

/-- $S^2 = I$ on the symmetric odd slab $z \in [-M, M]$. -/
lemma slabParityMatrix_mul_self (M : ℕ) :
    slabParityMatrix M * slabParityMatrix M = 1 := by
  ext z z'
  simp only [slabParityMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (negSlab z)]
  · by_cases h : z = z'
    · subst h
      have hneg : ((-1 : ℂ) ^ (-z.1)) = ((-1 : ℂ) ^ z.1)⁻¹ := zpow_neg _ _
      have hne : ((-1 : ℂ) ^ z.1) ≠ 0 := zpow_ne_zero _ (by norm_num)
      simp [hneg, mul_inv_cancel₀ hne]
    · have hne : z' ≠ z := Ne.symm h
      simp [hne, h]
  · intro y _ hy
    simp [hy]
  · intro hy
    exact False.elim (hy (Finset.mem_univ _))

/-- Momentum-space anti-$\mathcal{PT}$ operator $(\mathcal{R}_{\vec{k}}\psi)_z = (-1)^z \psi_{-z}^*$
acting on slab states $\psi : [-M, M] \to \mathbb{C}$. -/
@[expose] noncomputable def slabAntiPT (M : ℕ) (ψ : SlabIndex M → ℂ) (z : SlabIndex M) : ℂ :=
  ((-1 : ℂ) ^ z.1) * star (ψ (negSlab z))

lemma slabAntiPT_eq_mulVec (M : ℕ) (ψ : SlabIndex M → ℂ) :
    slabAntiPT M ψ = slabParityMatrix M *ᵥ star ψ := by
  ext z
  simp only [slabAntiPT, slabParityMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (negSlab z)]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hy
    exact False.elim (hy (Finset.mem_univ _))

@[simp]
lemma slabAntiPT_involutive (M : ℕ) (ψ : SlabIndex M → ℂ) :
    slabAntiPT M (slabAntiPT M ψ) = ψ := by
  ext z
  have hneg : ((-1 : ℂ) ^ (-z.1)) = ((-1 : ℂ) ^ z.1)⁻¹ := zpow_neg _ _
  have hne : ((-1 : ℂ) ^ z.1) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hstar : star ((-1 : ℂ) ^ (-z.1)) = ((-1 : ℂ) ^ (-z.1)) := by
    rw [star_zpow₀, star_neg, star_one]
  simp only [slabAntiPT, negSlab_val, negSlab_negSlab, star_mul, hstar, star_star]
  rw [hneg, mul_comm (ψ z), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- The momentum-space Bloch Hamiltonian $\mathcal{H}(\vec{k})$ on the symmetric slab $[-M, M]$
is Hermitian for every transverse momentum $\vec{k} \in \mathbb{R}^{d-1}$. -/
theorem blochMatrix_isHermitian {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (V : ℤ → ℝ) {t : (Fin d → ℤ) →₀ ℂ} (hherm : IsHermitianHopping t)
    (M : ℕ) (k : Fin (d - 1) → ℝ) :
    (blochMatrix F V t M k).IsHermitian := by
  ext z z'
  simp only [Matrix.conjTranspose_apply, blochMatrix_apply, star_sub, star_sum, star_mul]
  congr 1
  · by_cases h : z = z'
    · subst h
      simp [Complex.conj_ofReal]
    · have h' : z' ≠ z := Ne.symm h
      simp [h, h']
  · refine Finset.sum_nbij (fun l => -l) ?_ ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hls, hzl⟩
      refine Finset.mem_filter.mpr ⟨(support_neg_mem_iff hherm l).mpr hls, ?_⟩
      rw [zCoord_neg, hzl]
      ring
    · intro l₁ _ l₂ _ h
      exact neg_injective h
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hls, hzl⟩
      refine ⟨-l, Finset.mem_filter.mpr ⟨(support_neg_mem_iff hherm l).mpr hls, ?_⟩, neg_neg l⟩
      rw [zCoord_neg, hzl]
      ring
    · intro l _
      have htl : star (t l) = t (-l) := by
        have h := congr_arg star (hherm l)
        simpa using h.symm
      rw [htl, mul_comm]
      congr 1
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [UnimodularFrame.eta_neg, Pi.neg_apply, Int.cast_neg,
        ← Complex.ofReal_intCast, map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal,
        mul_neg, Finset.sum_neg_distrib, neg_mul]

/-- Matrix conjugation form of the momentum-space anti-$\mathcal{PT}$ symmetry:
$S \overline{\mathcal{H}(\vec{k})} S = -\mathcal{H}(\vec{k})$. -/
theorem blochMatrix_antiPT_conj {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    {V : ℤ → ℝ} {t : (Fin d → ℤ) →₀ ℂ} (hV : IsOddPotential V)
    (hanti : IsAntiPTHopping α t) (hsymm : ∀ l, -l ∈ t.support ↔ l ∈ t.support)
    (M : ℕ) (k : Fin (d - 1) → ℝ) :
    slabParityMatrix M * (blochMatrix F V t M k).map star * slabParityMatrix M =
      -blochMatrix F V t M k := by
  ext z z'
  simp only [Matrix.mul_apply, slabParityMatrix, Matrix.of_apply, Matrix.map_apply,
    Matrix.neg_apply]
  rw [Finset.sum_eq_single (negSlab z')]
  · rw [Finset.sum_eq_single (negSlab z)]
    · simp only [↓reduceIte, negSlab_negSlab, blochMatrix_apply, star_sub]
      have hdiag :
          ((-1 : ℂ) ^ z.1) *
            (star (if negSlab z = negSlab z' then (V (negSlab z).1 : ℂ) else 0) *
              ((-1 : ℂ) ^ (negSlab z').1)) =
          -(if z = z' then (V z.1 : ℂ) else 0) := by
        by_cases hzz : z = z'
        · subst hzz
          have hneg : ((-1 : ℂ) ^ (-z.1)) = ((-1 : ℂ) ^ z.1)⁻¹ := zpow_neg _ _
          have hne : ((-1 : ℂ) ^ z.1) ≠ 0 := zpow_ne_zero _ (by norm_num)
          simp only [↓reduceIte, negSlab_val, Complex.star_def, map_neg, Complex.conj_ofReal,
            hV z.1, ofReal_neg, hneg]
          have hring :
              ((-1 : ℂ) ^ z.1) * (-(V z.1 : ℂ) * ((-1 : ℂ) ^ z.1)⁻¹) =
              -(V z.1 : ℂ) * (((-1 : ℂ) ^ z.1) * ((-1 : ℂ) ^ z.1)⁻¹) := by ring
          rw [hring, mul_inv_cancel₀ hne, mul_one]
        · have hnegzz : negSlab z ≠ negSlab z' := fun h =>
            hzz (by simpa using congr_arg negSlab h)
          simp [hzz, hnegzz]
      have hhopSum :
          star (∑ l ∈ t.support with zCoord α l = (negSlab z').1 - (negSlab z).1,
            t l * Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ))) =
          ∑ l ∈ t.support with zCoord α l = z'.1 - z.1,
            star (t (-l)) *
              Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ)) := by
        rw [star_sum]
        refine Finset.sum_nbij (fun l => -l) ?_ ?_ ?_ ?_
        · intro l hl
          rcases Finset.mem_filter.mp hl with ⟨hls, hzl⟩
          refine Finset.mem_filter.mpr ⟨(hsymm l).mpr hls, ?_⟩
          simp only [zCoord_neg, negSlab_val] at hzl ⊢
          linarith
        · intro l₁ _ l₂ _ h
          exact neg_injective h
        · intro l hl
          rcases Finset.mem_filter.mp hl with ⟨hls, hzl⟩
          refine ⟨-l, Finset.mem_filter.mpr ⟨(hsymm l).mpr hls, ?_⟩, neg_neg l⟩
          simp only [zCoord_neg, negSlab_val] at hzl ⊢
          linarith
        · intro l _
          simp only [star_mul, neg_neg]
          rw [mul_comm]
          congr 1
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [UnimodularFrame.eta_neg, Pi.neg_apply, Int.cast_neg,
            ← Complex.ofReal_intCast, map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal,
            mul_neg, Finset.sum_neg_distrib, neg_mul]
      rw [mul_sub_left_distrib, mul_sub_right_distrib, mul_assoc, hdiag, hhopSum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      have hsumEq :
          (∑ l ∈ t.support with zCoord α l = z'.1 - z.1,
            ((-1 : ℂ) ^ z.1) *
              (star (t (-l)) *
                Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ))) *
              ((-1 : ℂ) ^ (negSlab z').1)) =
          ∑ l ∈ t.support with zCoord α l = z'.1 - z.1,
            -(t l * Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ))) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hzl : zCoord α l = z'.1 - z.1 := (Finset.mem_filter.mp hl).2
        have htl : star (t (-l)) = -((-1 : ℂ) ^ zCoord α l) * t l := hanti l
        have hz' : z'.1 = z.1 + zCoord α l := by linarith
        have hneg : ((-1 : ℂ) ^ (-z'.1)) = ((-1 : ℂ) ^ z'.1)⁻¹ := zpow_neg _ _
        have hne : ((-1 : ℂ) ^ z'.1) ≠ 0 := zpow_ne_zero _ (by norm_num)
        have hpow : ((-1 : ℂ) ^ z'.1) = ((-1 : ℂ) ^ z.1) * ((-1 : ℂ) ^ zCoord α l) := by
          rw [hz', _root_.zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        simp only [negSlab_val]
        rw [htl, hneg, hpow]
        have hcancel :
            ((-1 : ℂ) ^ z.1) *
              (-((-1 : ℂ) ^ zCoord α l) * t l *
                Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ))) *
              (((-1 : ℂ) ^ z.1) * ((-1 : ℂ) ^ zCoord α l))⁻¹ =
            -(t l * Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ))) *
              ((((-1 : ℂ) ^ z.1) * ((-1 : ℂ) ^ zCoord α l)) *
                (((-1 : ℂ) ^ z.1) * ((-1 : ℂ) ^ zCoord α l))⁻¹) := by
          ring
        rw [hcancel, ← hpow, mul_inv_cancel₀ hne, mul_one]
      simp only [Finset.mul_sum] at hsumEq
      rw [hsumEq, Finset.sum_neg_distrib]
      ring
    · intro y _ hy
      simp [hy]
    · intro hy
      exact False.elim (hy (Finset.mem_univ _))
  · intro w _ hw
    have hw' : z' ≠ negSlab w := fun h => hw ((negSlab_eq_iff w z').mp h.symm)
    simp [hw']
  · intro hw
    exact False.elim (hw (Finset.mem_univ _))

/-- Momentum-space anti-$\mathcal{PT}$ anticommutation on vectors:
$\mathcal{R}_{\vec{k}}(\mathcal{H}(\vec{k})\psi) =
  -\mathcal{H}(\vec{k})(\mathcal{R}_{\vec{k}}\psi)$. -/
theorem blochMatrix_antiPT_mulVec {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    {V : ℤ → ℝ} {t : (Fin d → ℤ) →₀ ℂ} (hV : IsOddPotential V)
    (hanti : IsAntiPTHopping α t) (hsymm : ∀ l, -l ∈ t.support ↔ l ∈ t.support)
    (M : ℕ) (k : Fin (d - 1) → ℝ) (ψ : SlabIndex M → ℂ) :
    slabAntiPT M ((blochMatrix F V t M k) *ᵥ ψ) =
      -((blochMatrix F V t M k) *ᵥ (slabAntiPT M ψ)) := by
  set H := blochMatrix F V t M k
  set S := slabParityMatrix M
  have hstar : star (H *ᵥ ψ) = H.map star *ᵥ star ψ := by
    ext z
    simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hconj := blochMatrix_antiPT_conj F hV hanti hsymm M k
  calc
    slabAntiPT M (H *ᵥ ψ) = S *ᵥ star (H *ᵥ ψ) := slabAntiPT_eq_mulVec M _
    _ = (S * H.map star) *ᵥ star ψ := by rw [hstar, Matrix.mulVec_mulVec]
    _ = ((S * H.map star) * 1) *ᵥ star ψ := by rw [Matrix.mul_one]
    _ = ((S * H.map star * S) * S) *ᵥ star ψ := by
      rw [← slabParityMatrix_mul_self M, ← Matrix.mul_assoc]
    _ = (-H * S) *ᵥ star ψ := by rw [hconj]
    _ = -(H *ᵥ (S *ᵥ star ψ)) := by
      rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    _ = -(H *ᵥ slabAntiPT M ψ) := by rw [← slabAntiPT_eq_mulVec]

/-- Spectral pairing: if $\psi \neq 0$ is an eigenvector of $\mathcal{H}(\vec{k})$ with eigenvalue
$E \in \mathbb{R}$, then $\mathcal{R}_{\vec{k}}\psi \neq 0$ is an eigenvector with eigenvalue
$-E$. -/
theorem blochMatrix_eigenpair_neg {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    {V : ℤ → ℝ} {t : (Fin d → ℤ) →₀ ℂ} (hV : IsOddPotential V)
    (hanti : IsAntiPTHopping α t) (hsymm : ∀ l, -l ∈ t.support ↔ l ∈ t.support)
    (M : ℕ) (k : Fin (d - 1) → ℝ) {E : ℝ} {ψ : SlabIndex M → ℂ}
    (hpsi : ψ ≠ 0) (heig : (blochMatrix F V t M k) *ᵥ ψ = (E : ℂ) • ψ) :
    slabAntiPT M ψ ≠ 0 ∧
      (blochMatrix F V t M k) *ᵥ (slabAntiPT M ψ) = ((-E : ℝ) : ℂ) • (slabAntiPT M ψ) := by
  refine ⟨?_, ?_⟩
  · intro hzero
    apply hpsi
    have h0 : slabAntiPT M 0 = 0 := by
      ext z
      simp [slabAntiPT]
    have hinv := congr_arg (slabAntiPT M) hzero
    rw [slabAntiPT_involutive, h0] at hinv
    exact hinv
  · have h1 := blochMatrix_antiPT_mulVec F hV hanti hsymm M k ψ
    rw [heig] at h1
    have h2 : slabAntiPT M ((E : ℂ) • ψ) = (E : ℂ) • slabAntiPT M ψ := by
      ext z
      simp only [slabAntiPT, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      ring
    rw [h2] at h1
    ext z
    have hz := congr_fun h1 z
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg] at hz ⊢
    calc
      (blochMatrix F V t M k *ᵥ slabAntiPT M ψ) z =
          -(-(blochMatrix F V t M k *ᵥ slabAntiPT M ψ) z) := by ring
      _ = -((E : ℂ) * slabAntiPT M ψ z) := by rw [← hz]
      _ = -(E : ℂ) * slabAntiPT M ψ z := by ring

/-- The symmetric slab $z \in [-M, M]$ has odd cardinality $2M + 1$. -/
theorem card_slabIndex_odd (M : ℕ) : Odd (Fintype.card (SlabIndex M)) := by
  have hcard : Fintype.card (SlabIndex M) = 2 * M + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  rw [hcard]
  exact ⟨M, rfl⟩

/-- Determinant vanishing $\det \mathcal{H}(\vec{k}) = 0$ at every transverse momentum
$\vec{k} \in \mathbb{R}^{d-1}$ for any symmetric odd slab $z \in [-M, M]$. -/
theorem blochMatrix_det_eq_zero {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    {V : ℤ → ℝ} {t : (Fin d → ℤ) →₀ ℂ} (hherm : IsHermitianHopping t)
    (hV : IsOddPotential V) (hanti : IsAntiPTHopping α t)
    (M : ℕ) (k : Fin (d - 1) → ℝ) :
    (blochMatrix F V t M k).det = 0 := by
  set H := blochMatrix F V t M k
  have hH : H.IsHermitian := blochMatrix_isHermitian F V hherm M k
  have hdet_real : star H.det = H.det := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [star_prod, Complex.conj_ofReal]
  have hdet_map : (H.map star).det = star H.det := by
    simpa [RingHom.mapMatrix_apply] using
      (RingHom.map_det (starRingEnd ℂ) H).symm
  have hconj := blochMatrix_antiPT_conj F hV hanti (support_neg_mem_iff hherm) M k
  have hdet_conj : (-H).det = H.det := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      slabParityMatrix_mul_self, Matrix.det_one, one_mul, hdet_map, hdet_real]
  have hdet_neg : (-H).det = -H.det := by
    rw [Matrix.det_neg, (card_slabIndex_odd M).neg_one_pow, neg_one_mul]
  rw [hdet_neg] at hdet_conj
  linear_combination -(1 / 2 : ℂ) * hdet_conj

/-- Existence of a zero eigenvalue $E_{i_0}(\vec{k}) = 0$ in the Hermitian Bloch spectrum at
every momentum $\vec{k} \in \mathbb{R}^{d-1}$, forming an exact $E = 0$ flat band. -/
theorem exists_zero_eigenvalue_blochMatrix {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    {V : ℤ → ℝ} {t : (Fin d → ℤ) →₀ ℂ} (hherm : IsHermitianHopping t)
    (hV : IsOddPotential V) (hanti : IsAntiPTHopping α t)
    (M : ℕ) (k : Fin (d - 1) → ℝ) :
    ∃ i₀ : SlabIndex M,
      (blochMatrix_isHermitian F V hherm M k).eigenvalues i₀ = 0 := by
  have hH := blochMatrix_isHermitian F V hherm M k
  have hprod : (∏ i : SlabIndex M, (hH.eigenvalues i : ℂ)) = 0 := by
    have hdet := hH.det_eq_prod_eigenvalues
    rw [blochMatrix_det_eq_zero F hherm hV hanti M k] at hdet
    exact hdet.symm
  rcases Finset.prod_eq_zero_iff.mp hprod with ⟨i₀, _, hi₀⟩
  exact ⟨i₀, Complex.ofReal_eq_zero.mp hi₀⟩

/-- Existence of a nonzero flat-band eigenstate $\psi(\vec{k}) \neq 0$ with
$\mathcal{H}(\vec{k})\psi(\vec{k}) = 0$ at every momentum $\vec{k} \in \mathbb{R}^{d-1}$. -/
theorem exists_zero_mode_blochMatrix {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    {V : ℤ → ℝ} {t : (Fin d → ℤ) →₀ ℂ} (hherm : IsHermitianHopping t)
    (hV : IsOddPotential V) (hanti : IsAntiPTHopping α t)
    (M : ℕ) (k : Fin (d - 1) → ℝ) :
    ∃ ψ : SlabIndex M → ℂ, ψ ≠ 0 ∧ (blochMatrix F V t M k) *ᵥ ψ = 0 := by
  have hH := blochMatrix_isHermitian F V hherm M k
  rcases exists_zero_eigenvalue_blochMatrix F hherm hV hanti M k with ⟨i₀, hi₀⟩
  refine ⟨⇑(hH.eigenvectorBasis i₀), ?_, ?_⟩
  · intro hzero
    have hnorm := (hH.eigenvectorBasis.orthonormal.1 i₀)
    have hzero' : (hH.eigenvectorBasis i₀) = 0 := by
      ext z
      exact congr_fun hzero z
    rw [hzero', norm_zero] at hnorm
    norm_num at hnorm
  · rw [hH.mulVec_eigenvectorBasis i₀, hi₀]
    ext z
    simp

end

end Papers.arxiv_2409_11336

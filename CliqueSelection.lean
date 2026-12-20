import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

open Finset
noncomputable section
namespace CliqueSelection

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem common_mass (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (A B : Finset V)
    (ha : 3 * (∑ i, x i) ≤ 4 * ∑ i ∈ A, x i)
    (hb : 3 * (∑ i, x i) ≤ 4 * ∑ i ∈ B, x i) :
    (∑ i, x i) / 2 ≤ ∑ i ∈ A ∩ B, x i := by
  have ht := sum_le_sum_of_subset_of_nonneg (subset_univ (A ∪ B))
    (f := x) (fun i _ _ => hx i)
  have he : (∑ i ∈ A ∪ B, x i) + (∑ i ∈ A ∩ B, x i) =
      (∑ i ∈ A, x i) + ∑ i ∈ B, x i := sum_union_inter
  linarith

theorem large_overlap (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (A B : Finset V)
    (ha : 3 * (∑ i, x i) ≤ 4 * ∑ i ∈ A, x i)
    (hb : 3 * (∑ i, x i) ≤ 4 * ∑ i ∈ B, x i)
    {p r : ℝ} (hp : 1 ≤ p)
    (he : r ^ (p-1) * (∑ i, x i ^ p) < ((∑ i, x i) / 2) ^ p) :
    r < ((A ∩ B).card : ℝ) := by
  by_contra! h
  have ht := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (A ∩ B) (f := x)
    hp (fun i _ => hx i)
  have hc := Real.rpow_le_rpow (by positivity) h (sub_nonneg.mpr hp)
  have hn : ∀ i, 0 ≤ x i ^ p := fun i => Real.rpow_nonneg (hx i) _
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (A ∩ B))
    (f := fun i => x i ^ p) (fun i _ _ => hn i)
  have hr : 0 ≤ r := le_trans (by positivity) h
  apply (not_lt_of_ge _ ) he
  exact (Real.rpow_le_rpow (div_nonneg (sum_nonneg fun i _ => hx i) (by norm_num))
    (common_mass x hx A B ha hb) (by linarith : 0 ≤ p)).trans
    (ht.trans (mul_le_mul hc hs (sum_nonneg fun i _ => hn i) (Real.rpow_nonneg hr _)))

def survive (N : V → Finset V) (x : V → ℝ) (r : ℝ) (i : V) : Prop :=
  0 < x i ∧ 3 * (∑ j, x j) ≤ 4 * ∑ j ∈ N i, x j ∧
  ∀ j, 0 < x j → r < ((N i ∩ N j).card : ℝ) → j ∈ N i

theorem survive_clique (N : V → Finset V) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    {p r : ℝ} (hp : 1 ≤ p)
    (he : r ^ (p-1) * (∑ i, x i ^ p) < ((∑ i, x i) / 2) ^ p)
    {i j : V} (hi : survive N x r i) (hj : survive N x r j) :
    j ∈ N i := by
  exact hi.2.2 _ hj.1 (large_overlap x hx (N i) (N j) hi.2.1 hj.2.1 hp he)

theorem pair_count (N : V → Finset V) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (i : V) : ∑ j, (N i ∩ N j).card = ∑ k ∈ N i, (N k).card := by
  calc
    _ = ∑ j, ∑ k ∈ N i, if k ∈ N j then 1 else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp [filter_mem_eq_inter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp_rw [sym _ k]
      rw [← sum_filter]
      simp

theorem few_candidates (N : V → Finset V) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {D : ℕ} (hD : ∀ i, (N i).card ≤ D) (i : V) (r : ℝ)
    (S : Finset V) (hs : ∀ j ∈ S, r ≤ ((N i ∩ N j).card : ℝ)) :
    S.card * r ≤ (D : ℝ)^2 := by
  have h : ∑ j, (N i ∩ N j).card ≤ D^2 := by
    rw [pair_count N sym i, sq]
    exact (sum_le_card_nsmul _ _ D (fun k _ => hD k)).trans
      (by simpa using Nat.mul_le_mul_right D (hD i))
  have hl := sum_le_sum hs
  rw [sum_const, nsmul_eq_mul] at hl
  refine hl.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun j _ _ => by positivity)).trans ?_)
  exact_mod_cast h

#print axioms common_mass
#print axioms large_overlap
#print axioms survive_clique
#print axioms pair_count
#print axioms few_candidates
theorem sign_triangle {x y z : ℝ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    x*y+y*z ≤ 1+x*z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> norm_num

theorem scalar_tangent {x p : ℝ} (hx : 0 ≤ x) (hp : 2 ≤ p) :
    (p/2-1)*(x-1)^2 ≤ x^p-1-p/2*(x^2-1) := by
  have h := one_add_mul_self_le_rpow_one_add (s := x-1) (p := p-1)
    (by linarith) (by linarith)
  rw [show 1+(x-1) = x by ring] at h
  have he : x^(p-1)*x = x^p := by
    rw [← Real.rpow_add_one' hx (by linarith : p-1+1 ≠ 0)]
    ring_nf
  linarith only [mul_le_mul_of_nonneg_right h hx, he]

def gap : ℝ := Real.sqrt (1+(Real.sqrt 5-2)/4)-1

theorem gap_pos : 0 < gap := by
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hc : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hs : 1 < 1+(Real.sqrt 5-2)/4 := by linarith
  unfold gap
  have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hs
  rw [Real.sqrt_one] at h
  linarith

theorem lag_gap {v b u w d : ℝ} (hd : 0 ≤ d)
    (ht : Real.sqrt 5 = v+2*b)
    (h0 : v-1 ≤ (2+d)*d) (h1 : b-u ≤ (2+d)*d)
    (h2 : w ≤ (2+d)*d) (hs : 2*u ≤ 1+w) : gap ≤ d := by
  unfold gap
  rw [sub_le_iff_le_add,Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

#print axioms sign_triangle
#print axioms scalar_tangent
#print axioms gap_pos
#print axioms lag_gap
end CliqueSelection

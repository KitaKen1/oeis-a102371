import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

#eval Lean.versionString

/-!
# OEIS A102371: standalone Lean4Web proof

This file reproduces the current Formal Conjectures definitions of A102371 and A105033,
then proves the A102371 target using mathlib only.
-/

namespace OeisA102371

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n' + 2 =>
      let previous := a (n' + 1)
      previous ^^^ (previous + (n' + 2))

end OeisA102371

namespace OeisA105033

def a (n : ℕ) : ℕ :=
  n - (Finset.range n).sum (fun k ↦
    if 2 ^ (k + 1) ≤ n ∧ n % 2 ^ (k + 1) = k then 2 ^ (k + 1) else 0)

end OeisA105033

open Finset
open scoped BigOperators

namespace OeisA102371Lean4Web

def hit (n k : ℕ) : Bool :=
  decide (2 ^ (k + 1) ≤ n ∧ n % 2 ^ (k + 1) = k)

def carryIndices (n : ℕ) : List ℕ :=
  0 :: ((List.range n).filter (hit n)).map (· + 1)

def carry (n : ℕ) : ℕ :=
  ((carryIndices n).map fun i ↦ 2 ^ i).sum

def removed (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if hit n k then 2 ^ (k + 1) else 0

def selected (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun k ↦ hit n k = true

lemma removed_eq_sum_selected (n : ℕ) :
    removed n = ∑ k ∈ selected n, 2 ^ (k + 1) := by
  simp [removed, selected, Finset.sum_filter]

lemma filter_map_sum_eq (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    ((l.filter p).map f).sum =
      (l.map fun k ↦ if p k then f k else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases h : p a <;> simp [h, ih]

lemma list_sum_range_eq_finset_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma carry_eq_removed_add_one (n : ℕ) : carry n = removed n + 1 := by
  rw [carry, carryIndices]
  simp only [List.map_cons, List.sum_cons, pow_zero, List.map_map]
  rw [filter_map_sum_eq, list_sum_range_eq_finset_sum]
  simp [removed, Nat.add_comm]

lemma hit_below_iff {n K j : ℕ} (hK : hit n K = true) (hjK : j < K) :
    hit n j = true ↔ hit K j = true := by
  rcases of_decide_eq_true hK with ⟨hpKn, hmodK⟩
  have hdvd : 2 ^ (j + 1) ∣ 2 ^ (K + 1) :=
    Nat.pow_dvd_pow 2 (Nat.add_le_add_right hjK.le 1)
  constructor
  · intro hj
    rcases of_decide_eq_true hj with ⟨hpjn, hmodj⟩
    have hKmodj : K % 2 ^ (j + 1) = j := by
      calc
        K % 2 ^ (j + 1) = n % 2 ^ (K + 1) % 2 ^ (j + 1) := by rw [hmodK]
        _ = n % 2 ^ (j + 1) := Nat.mod_mod_of_dvd n hdvd
        _ = j := hmodj
    have hpjK : 2 ^ (j + 1) ≤ K := by
      by_contra hnot
      have hlt : K < 2 ^ (j + 1) := Nat.lt_of_not_ge hnot
      rw [Nat.mod_eq_of_lt hlt] at hKmodj
      exact hjK.ne (hKmodj.symm)
    exact decide_eq_true ⟨hpjK, hKmodj⟩
  · intro hj
    rcases of_decide_eq_true hj with ⟨hpjK, hKmodj⟩
    have hKn : K ≤ n := hmodK ▸ Nat.mod_le n (2 ^ (K + 1))
    have hmodj : n % 2 ^ (j + 1) = j := by
      calc
        n % 2 ^ (j + 1) = n % 2 ^ (K + 1) % 2 ^ (j + 1) :=
          (Nat.mod_mod_of_dvd n hdvd).symm
        _ = K % 2 ^ (j + 1) := by rw [hmodK]
        _ = j := hKmodj
    exact decide_eq_true ⟨hpjK.trans hKn, hmodj⟩

lemma selected_eq_insert_of_max {n K : ℕ} (hKmem : K ∈ selected n)
    (hmax : ∀ j ∈ selected n, j ≤ K) :
    selected n = insert K (selected K) := by
  have hKrange : K < n := (Finset.mem_filter.mp hKmem).1 |> Finset.mem_range.mp
  have hKhit : hit n K = true := (Finset.mem_filter.mp hKmem).2
  apply Finset.ext
  intro j
  simp only [Finset.mem_insert, selected, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hj
    by_cases hjK : j = K
    · exact Or.inl hjK
    · right
      have hjle : j ≤ K := hmax j (by simpa [selected] using hj)
      have hjlt : j < K := Nat.lt_of_le_of_ne hjle hjK
      exact ⟨hjlt, (hit_below_iff hKhit hjlt).mp hj.2⟩
  · rintro (rfl | hj)
    · exact ⟨hKrange, hKhit⟩
    · exact ⟨hj.1.trans hKrange, (hit_below_iff hKhit hj.1).mpr hj.2⟩

lemma removed_le (n : ℕ) : removed n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [removed_eq_sum_selected]
      by_cases hempty : selected n = ∅
      · simp [hempty]
      · have hne : (selected n).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        let K := (selected n).max' hne
        have hKmem : K ∈ selected n := Finset.max'_mem _ _
        have hKrange : K < n := (Finset.mem_filter.mp hKmem).1 |> Finset.mem_range.mp
        have hKhit : hit n K = true := (Finset.mem_filter.mp hKmem).2
        have hmax : ∀ j ∈ selected n, j ≤ K := by
          intro j hj
          exact Finset.le_max' _ _ hj
        rw [selected_eq_insert_of_max hKmem hmax, Finset.sum_insert]
        · rw [← removed_eq_sum_selected]
          have hrec : removed K ≤ K := ih K hKrange
          rcases of_decide_eq_true hKhit with ⟨hp, hmod⟩
          have hq : 1 ≤ n / 2 ^ (K + 1) :=
            (Nat.one_le_div_iff (Nat.two_pow_pos _)).2 hp
          have hpMul : 2 ^ (K + 1) ≤ 2 ^ (K + 1) * (n / 2 ^ (K + 1)) := by
            simpa using Nat.mul_le_mul_left (2 ^ (K + 1)) hq
          calc
            2 ^ (K + 1) + removed K ≤ 2 ^ (K + 1) + K :=
              Nat.add_le_add_left hrec _
            _ ≤ 2 ^ (K + 1) * (n / 2 ^ (K + 1)) + K :=
              Nat.add_le_add_right hpMul K
            _ = 2 ^ (K + 1) * (n / 2 ^ (K + 1)) + n % 2 ^ (K + 1) :=
              congrArg (fun x ↦ 2 ^ (K + 1) * (n / 2 ^ (K + 1)) + x) hmod.symm
            _ = n := Nat.div_add_mod n (2 ^ (K + 1))
        · simp [selected]

def sloping (n : ℕ) : ℕ := n - removed n

lemma carry_le_succ (n : ℕ) : carry n ≤ n + 1 := by
  rw [carry_eq_removed_add_one]
  exact Nat.add_le_add_right (removed_le n) 1

lemma sloping_add_carry (n : ℕ) : sloping n + carry n = n + 1 := by
  rw [sloping, carry_eq_removed_add_one, ← Nat.add_assoc,
    Nat.sub_add_cancel (removed_le n)]

lemma carry_lt_two_pow_succ (n : ℕ) : carry n < 2 ^ (n + 1) :=
  (carry_le_succ n).trans_lt n.succ.lt_two_pow_self

lemma carryIndices_sorted (n : ℕ) : (carryIndices n).SortedLT := by
  rw [carryIndices]
  apply List.Pairwise.sortedLT
  apply List.Pairwise.cons
  · intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨k, _, rfl⟩ := ha
    exact Nat.zero_lt_succ k
  · rw [List.pairwise_map]
    exact ((List.sortedLT_range n).pairwise.filter (hit n)).imp
      (fun h ↦ Nat.add_lt_add_right h 1)

lemma bitIndices_carry (n : ℕ) : (carry n).bitIndices = carryIndices n := by
  rw [carry]
  exact Nat.bitIndices_sum_map_two_pow (carryIndices_sorted n)

lemma mem_bitIndices_iff_testBit (n i : ℕ) :
    i ∈ n.bitIndices ↔ n.testBit i = true := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
      cases b <;> cases i <;>
        simp [ih, Nat.testBit_add_one, Nat.mul_add_div]

lemma carry_testBit (n i : ℕ) :
    (carry n).testBit i = match i with
      | 0 => true
      | j + 1 => hit n j := by
  rw [Bool.eq_iff_iff, ← mem_bitIndices_iff_testBit, bitIndices_carry]
  cases i with
  | zero => simp [carryIndices]
  | succ j =>
      simp only [carryIndices, List.mem_cons, Nat.succ_ne_zero, false_or,
        List.mem_map, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨k, ⟨hk, hhit⟩, hkj⟩
        have : k = j := Nat.add_right_cancel hkj
        subst k
        exact hhit
      · intro hhit
        have hpow : j < 2 ^ (j + 1) :=
          j.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))
        have hjn : j < n := by
          have hle : 2 ^ (j + 1) ≤ n := (of_decide_eq_true hhit).1
          exact hpow.trans_le hle
        exact ⟨j, ⟨hjn, hhit⟩, rfl⟩

lemma carry_mod_of_hit {n r : ℕ} (hr : hit n r = true) :
    carry n % 2 ^ (r + 2) = 2 ^ (r + 1) + carry r := by
  have hcr : carry r < 2 ^ (r + 1) := carry_lt_two_pow_succ r
  have hsum : 2 ^ (r + 1) + carry r < 2 ^ (r + 2) := by
    calc
      2 ^ (r + 1) + carry r < 2 ^ (r + 1) + 2 ^ (r + 1) :=
        Nat.add_lt_add_left hcr _
      _ = 2 * 2 ^ (r + 1) := (two_mul _).symm
      _ = 2 ^ (r + 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ (r + 2) := by
        rw [show r + 2 = (r + 1) + 1 by omega]
        exact (Nat.pow_succ 2 (r + 1)).symm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < r + 2
  · simp only [hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
        rw [Nat.testBit_two_pow_add_gt (Nat.zero_lt_succ r)]
        exact (carry_testBit n 0).trans (carry_testBit r 0).symm
    | succ j =>
        by_cases hj : j < r
        · have hsj : j + 1 < r + 1 := Nat.add_lt_add_right hj 1
          rw [Nat.testBit_two_pow_add_gt hsj, carry_testBit, carry_testBit]
          exact Bool.eq_iff_iff.mpr (hit_below_iff hr hj)
        · have hjr : j = r := by omega
          subst j
          simp [carry_testBit, hr, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow hcr]
  · have hpow : 2 ^ (r + 2) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
    have hri : 2 ^ (r + 1) + carry r < 2 ^ i := hsum.trans_le hpow
    simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow hri).symm

lemma testBit_eq_true_iff_two_pow_le_mod (x j : ℕ) :
    x.testBit j = true ↔ 2 ^ j ≤ x % 2 ^ (j + 1) := by
  let y := x % 2 ^ (j + 1)
  have hy : y < 2 ^ (j + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbit : y.testBit j = x.testBit j := by
    simp [y, Nat.testBit_mod_two_pow]
  constructor
  · intro h
    exact Nat.ge_two_pow_of_testBit (hbit.trans h)
  · intro h
    have hdiv : y / 2 ^ j = 1 := by
      apply Nat.div_eq_of_lt_le (k := 1)
      · simpa using h
      · simpa [Nat.pow_succ, Nat.mul_comm] using hy
    rw [← hbit, Nat.testBit_eq_decide_div_mod_eq, hdiv]
    simp

lemma hit_succ_iff_sloping_bit_of_hit {n r : ℕ} (hr : hit n r = true) :
    hit (n + 1) (r + 1) = true ↔ (sloping n).testBit (r + 1) = true := by
  let p := 2 ^ (r + 1)
  let P := 2 ^ (r + 2)
  let s := r + 1
  let x := sloping n % P
  let y := carry n % P
  let z := (n + 1) % P
  have hp0 : 0 < p := by exact Nat.two_pow_pos _
  have hslt : s < p := by simpa [s, p] using r.succ.lt_two_pow_self
  have hP : P = 2 * p := by
    simp only [P, p]
    rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hP0 : 0 < P := by exact Nat.two_pow_pos _
  rcases of_decide_eq_true hr with ⟨hpn, hmod⟩
  have hNmodp : (n + 1) % p = s := by
    calc
      (n + 1) % p = (n % p + 1 % p) % p := Nat.add_mod n 1 p
      _ = (r + 1) % p := by rw [hmod]; simp
      _ = s := by simpa [s] using Nat.mod_eq_of_lt hslt
  have hpP : p ∣ P := by
    exact Nat.pow_dvd_pow 2 (by omega)
  have hzmodp : z % p = s := by
    calc
      z % p = (n + 1) % P % p := rfl
      _ = (n + 1) % p := Nat.mod_mod_of_dvd (n + 1) hpP
      _ = s := hNmodp
  have hzlt : z < P := by simpa [z] using Nat.mod_lt (n + 1) hP0
  have hq : p * (z / p) + s = z := by
    simpa [hzmodp] using Nat.div_add_mod z p
  have hqlt : z / p < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp0, ← hP]
    exact hzlt
  have hqle : z / p ≤ 1 := Nat.le_of_lt_succ hqlt
  have hqcases : z / p = 0 ∨ z / p = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp hqle
  have hzcases : z = s ∨ z = p + s := by
    rcases hqcases with hq0 | hq1
    · left
      simpa [hq0] using hq.symm
    · right
      simpa [hq1] using hq.symm
  have hy : y = p + carry r := by
    simpa [y, P, p] using carry_mod_of_hit hr
  have hcrle : carry r ≤ s := by simpa [s] using carry_le_succ r
  have hylt : y < P := by simpa [y] using Nat.mod_lt (carry n) hP0
  have hxlt : x < P := by simpa [x] using Nat.mod_lt (sloping n) hP0
  have hsumMod : (x + y) % P = z := by
    calc
      (x + y) % P = (sloping n + carry n) % P := by
        simp [x, y, Nat.add_mod]
      _ = (n + 1) % P := congrArg (fun t ↦ t % P) (sloping_add_carry n)
      _ = z := rfl
  have hsumlt : x + y < 2 * P := by omega
  have hz_iff_hx : z = s ↔ p ≤ x := by
    constructor
    · intro hzs
      by_cases hxy : x + y < P
      · have hrem : (x + y) % P = x + y := Nat.mod_eq_of_lt hxy
        omega
      · have hge : P ≤ x + y := Nat.le_of_not_gt hxy
        have hsub : x + y - P < P := by omega
        have hrem : (x + y) % P = x + y - P := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
        omega
    · intro hpx
      rcases hzcases with hzs | hzs
      · exact hzs
      · exfalso
        have hge : P ≤ x + y := by omega
        have hsub : x + y - P < P := by omega
        have hrem : (x + y) % P = x + y - P := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
        omega
  have hhit_iff : hit (n + 1) (r + 1) = true ↔ z = s := by
    rw [hit]
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      exact h.2
    · intro hzs
      refine ⟨?_, hzs⟩
      by_contra hnot
      have hlt : n + 1 < P := Nat.lt_of_not_ge hnot
      have hzN : z = n + 1 := by simpa [z] using Nat.mod_eq_of_lt hlt
      omega
  calc
    hit (n + 1) (r + 1) = true ↔ z = s := hhit_iff
    _ ↔ p ≤ x := hz_iff_hx
    _ ↔ (sloping n).testBit (r + 1) = true := by
      simpa [p, P, x] using (testBit_eq_true_iff_two_pow_le_mod (sloping n) (r + 1)).symm

lemma hit_succ_eq_and (n j : ℕ) :
    hit (n + 1) j = ((sloping n).testBit j && (carry n).testBit j) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true]
  cases j with
  | zero =>
      rw [carry_testBit]
      simp only [and_true, hit, decide_eq_true_eq]
      rw [← Nat.mod_two_eq_one_iff_testBit_zero]
      have hcmod : carry n % 2 = 1 :=
        Nat.mod_two_eq_one_iff_testBit_zero.mpr (by simpa using carry_testBit n 0)
      have hsum := sloping_add_carry n
      have hmodsum := congrArg (fun t ↦ t % 2) hsum
      have hslt := Nat.mod_lt (sloping n) (by decide : 0 < 2)
      have hnlt := Nat.mod_lt (n + 1) (by decide : 0 < 2)
      omega
  | succ r =>
      rw [carry_testBit]
      constructor
      · intro hnext
        rcases of_decide_eq_true hnext with ⟨hPnext, hmodnext⟩
        let p := 2 ^ (r + 1)
        let P := 2 ^ (r + 2)
        let q := (n + 1) / P
        have hp0 : 0 < p := Nat.two_pow_pos _
        have hrlt : r < p := r.lt_two_pow_self.trans
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r))
        have hP : P = p * 2 := by
          simp only [P, p]
          rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ]
        have hdecomp : P * q + (r + 1) = n + 1 := by
          simpa [q] using (hmodnext ▸ Nat.div_add_mod (n + 1) P)
        have hnEq : n = P * q + r := by omega
        have hPpos : 0 < P := by exact Nat.two_pow_pos _
        have hqpos : 1 ≤ q := (Nat.one_le_div_iff hPpos).2 hPnext
        have hpN : p ≤ n := by
          rw [hnEq]
          calc
            p ≤ P := by rw [hP]; omega
            _ ≤ P * q := by simpa using Nat.mul_le_mul_left P hqpos
            _ ≤ P * q + r := Nat.le_add_right _ _
        have hmodn : n % p = r := by
          rw [hnEq, hP, Nat.mul_assoc, Nat.mul_add_mod_self_left,
            Nat.mod_eq_of_lt hrlt]
        have hr : hit n r = true := decide_eq_true ⟨hpN, hmodn⟩
        exact ⟨(hit_succ_iff_sloping_bit_of_hit hr).mp hnext, hr⟩
      · rintro ⟨hbit, hr⟩
        exact (hit_succ_iff_sloping_bit_of_hit hr).mpr hbit

lemma carry_succ (n : ℕ) :
    carry (n + 1) = 2 * (sloping n &&& carry n) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
      rw [carry_testBit]
      simp [Nat.testBit_eq_decide_div_mod_eq]
  | succ j =>
      rw [carry_testBit]
      change hit (n + 1) j = (2 * (sloping n &&& carry n) + 1).testBit (j + 1)
      rw [hit_succ_eq_and]
      simp [Nat.testBit_add_one, Nat.mul_add_div, Nat.testBit_and]

lemma xor_add_twice_and (a b : ℕ) :
    (a ^^^ b) + 2 * (a &&& b) = a + b := by
  revert b
  refine Nat.binaryRec (motive := fun a ↦ ∀ b, (a ^^^ b) + 2 * (a &&& b) = a + b)
    (by intro b; simp) ?_ a
  intro ba a ih b
  refine Nat.binaryRec (motive := fun b ↦
    (Nat.bit ba a ^^^ b) + 2 * (Nat.bit ba a &&& b) = Nat.bit ba a + b)
    (by simp) ?_ b
  intro bb b _
  rw [Nat.xor_bit, Nat.land_bit]
  have h := ih b
  cases ba <;> cases bb <;> simp at * <;> omega

lemma sloping_succ (n : ℕ) :
    sloping (n + 1) = sloping n ^^^ carry n := by
  have h₁ := sloping_add_carry n
  have h₂ := sloping_add_carry (n + 1)
  have h₃ := carry_succ n
  have h₄ := xor_add_twice_and (sloping n) (carry n)
  omega

lemma complement_xor (w b c : ℕ) (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (2 ^ w - (b + 1)) ^^^ (2 ^ w + c) =
      2 ^ (w + 1) - ((b ^^^ c) + 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hxor : b ^^^ c < 2 ^ (w + 1) :=
    (Nat.xor_lt_two_pow hb hc).trans
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w))
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_succ hb,
    Nat.testBit_two_pow_sub_succ hxor]
  by_cases hi : i < w
  · have hi1 : i < w + 1 := hi.trans (Nat.lt_succ_self w)
    rw [Nat.testBit_two_pow_add_gt hi]
    simp only [hi, hi1, decide_true, Bool.true_and, Nat.testBit_xor]
    cases b.testBit i <;> cases c.testBit i <;> rfl
  · by_cases hi' : i = w
    · subst i
      simp only [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hc,
        Nat.testBit_lt_two_pow hb, Bool.not_false, Nat.testBit_xor,
        Nat.lt_add_one, decide_true, Bool.true_and,
        Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_bne]
    · have hle : w ≤ i := Nat.le_of_not_gt hi
      have hwi : w < i := Nat.lt_of_le_of_ne hle (Ne.symm hi')
      have hw1 : w + 1 ≤ i := hwi
      have hsum : 2 ^ w + c < 2 ^ i := by
        calc
          2 ^ w + c < 2 ^ w + 2 ^ w := Nat.add_lt_add_left hc _
          _ = 2 ^ (w + 1) := by rw [Nat.pow_succ, ← two_mul, Nat.mul_comm]
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hw1
      have hiw1 : ¬i < w + 1 := Nat.not_lt_of_ge hw1
      simp only [hi, decide_false, Bool.false_and, Nat.testBit_lt_two_pow hsum,
        Bool.false_bne, hiw1]

lemma sloping_eq_reference (n : ℕ) : sloping n = OeisA105033.a n := by
  simp [sloping, OeisA105033.a, removed, hit]

theorem a_formula_succ (m : ℕ) :
    OeisA102371.a (m + 1) = 2 ^ (m + 1) - 1 - sloping m := by
  induction m with
  | zero => simp [OeisA102371.a, sloping, removed]
  | succ m ih =>
      have hb : sloping m < 2 ^ (m + 1) := by
        exact (Nat.sub_le m (removed m)).trans_lt
          ((Nat.le_succ m).trans_lt m.succ.lt_two_pow_self)
      have hc : carry m < 2 ^ (m + 1) := carry_lt_two_pow_succ m
      have hprev :
          2 ^ (m + 1) - 1 - sloping m = 2 ^ (m + 1) - (sloping m + 1) := by
        omega
      have harg :
          (2 ^ (m + 1) - (sloping m + 1)) + (m + 2) =
            2 ^ (m + 1) + carry m := by
        have hsum := sloping_add_carry m
        omega
      rw [OeisA102371.a, ih, hprev, harg, complement_xor (m + 1) (sloping m) (carry m) hb hc]
      have hnext := sloping_succ m
      omega

theorem a_formula (n : ℕ) (hn : 0 < n) :
    OeisA102371.a n = 2 ^ n - 1 - OeisA105033.a (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm, sloping_eq_reference] using a_formula_succ m

/-- Standalone form of the current Formal Conjectures target. -/
theorem oeis_a102371 :
    ∀ n : ℕ, 0 < n →
      OeisA102371.a n = 2 ^ n - 1 - OeisA105033.a (n - 1) :=
  a_formula

#print axioms oeis_a102371

end OeisA102371Lean4Web

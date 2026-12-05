import OMAReductions.R_oeis_a382055_R1_H3_R1

/-!
The explicit witness proposed in the parent reduction works for every base
congruent to six modulo eight. Its digits form four arithmetic blocks.
Credit: Chai Wah Wu for A382055; @Alewawa for the proposed witness;
@josephabickel for the reduction; @rruana for the uniform digit proof.
-/

namespace A382055

def pairs (f g : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun j => [f j, g j]

theorem pairs_length (f g : ℕ → ℕ) (n : ℕ) : (pairs f g n).length = 2*n := by
  induction n with
  | zero => simp [pairs]
  | succ n ih => simp [pairs, List.range_succ, List.flatMap_append] at *; omega

theorem cast_digits (b : ℕ) (l : List ℕ) :
    ((Nat.ofDigits b l : ℕ) : ℤ) = Nat.ofDigits (b : ℤ) l := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a l ih => simp [Nat.ofDigits, ih]

theorem digits_append (b : ℤ) (a c : List ℕ) :
    Nat.ofDigits b (a ++ c) = Nat.ofDigits b a + b^a.length * Nat.ofDigits b c := by
  induction a with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih =>
    simp only [List.cons_append, Nat.ofDigits, ih, List.length_cons, pow_succ]
    ring

theorem pairs_value (b : ℤ) (f g : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits b (pairs f g n) =
      ∑ j ∈ Finset.range n, ((f j : ℤ) + b * g j) * (b^2)^j := by
  induction n with
  | zero => simp [pairs, Nat.ofDigits]
  | succ n ih =>
    rw [pairs, List.range_succ, List.flatMap_append]
    change Nat.ofDigits b (pairs f g n ++ [f n, g n]) = _
    rw [digits_append, pairs_length, ih, Finset.sum_range_succ]
    simp only [Nat.ofDigits]
    rw [pow_mul]
    ring

theorem affine_sum (x c d : ℤ) (n : ℕ) :
    (x-1)^2 * (∑ j ∈ Finset.range n, (c + d*j)*x^j) =
      c*(x-1)*(x^n-1) + d*((n:ℤ)*(x-1)*x^n-x*(x^n-1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    push_cast
    ring

def blockA (r : ℕ) : List ℕ := 2 :: pairs (fun j => 8*(r-j)) (fun j => 8*j+9) r
def blockB (r : ℕ) : List ℕ := pairs (fun j => 8*(r-j)+3) (fun j => 8*j+6) r ++ [3]
def blockC (r : ℕ) : List ℕ := pairs (fun j => 8*(r-j)+4) (fun j => 8*j+5) r ++ [4]
def blockD (r : ℕ) : List ℕ := 1 :: pairs (fun j => 8*(r-j)-1) (fun j => 8*j+10) r
def digits (r : ℕ) : List ℕ := blockA r ++ blockB r ++ blockC r ++ blockD r

theorem pairs_mem_left (f g : ℕ → ℕ) {r j : ℕ} (hj : j < r) : f j ∈ pairs f g r := by
  simp only [pairs, List.mem_flatMap, List.mem_range]
  exact ⟨j, hj, by simp⟩

theorem pairs_mem_right (f g : ℕ → ℕ) {r j : ℕ} (hj : j < r) : g j ∈ pairs f g r := by
  simp only [pairs, List.mem_flatMap, List.mem_range]
  exact ⟨j, hj, by simp⟩

theorem digits_perm (r : ℕ) : (digits r).Perm (List.range' 1 (8*r+4)) := by
  apply List.Perm.symm
  apply List.Subperm.perm_of_length_le
  · apply List.Nodup.subperm (List.nodup_range' ..)
    intro a ha
    have hb : 1 ≤ a ∧ a ≤ 8*r+4 := by
      rw [List.mem_range'_1] at ha
      omega
    have hmod : a % 8 < 8 := Nat.mod_lt _ (by decide)
    have hc : a ∈ blockA r ∨ a ∈ blockB r ∨ a ∈ blockC r ∨ a ∈ blockD r := by
      interval_cases hm : a % 8
      · left
        have h := pairs_mem_left (fun j => 8*(r-j)) (fun j => 8*j+9)
          (r := r) (j := r-a/8) (by omega)
        have he : 8*(r-(r-a/8)) = a := by omega
        rw [he] at h
        exact List.mem_cons_of_mem _ h
      · by_cases he : a = 1
        · subst a; right; right; right; simp [blockD]
        · left
          have h := pairs_mem_right (fun j => 8*(r-j)) (fun j => 8*j+9)
            (r := r) (j := a/8-1) (by omega)
          have he : 8*(a/8-1)+9 = a := by omega
          rw [he] at h
          exact List.mem_cons_of_mem _ h
      · by_cases he : a = 2
        · subst a; left; simp [blockA]
        · right; right; right
          have h := pairs_mem_right (fun j => 8*(r-j)-1) (fun j => 8*j+10)
            (r := r) (j := a/8-1) (by omega)
          have he : 8*(a/8-1)+10 = a := by omega
          rw [he] at h
          exact List.mem_cons_of_mem _ h
      · right; left
        by_cases he : a = 3
        · subst a; simp [blockB]
        · have h := pairs_mem_left (fun j => 8*(r-j)+3) (fun j => 8*j+6)
            (r := r) (j := r-a/8) (by omega)
          have he : 8*(r-(r-a/8))+3 = a := by omega
          rw [he] at h
          exact List.mem_append_left _ h
      · right; right; left
        by_cases he : a = 4
        · subst a; simp [blockC]
        · have h := pairs_mem_left (fun j => 8*(r-j)+4) (fun j => 8*j+5)
            (r := r) (j := r-a/8) (by omega)
          have he : 8*(r-(r-a/8))+4 = a := by omega
          rw [he] at h
          exact List.mem_append_left _ h
      · right; right; left
        have h := pairs_mem_right (fun j => 8*(r-j)+4) (fun j => 8*j+5)
          (r := r) (j := a/8) (by omega)
        have he : 8*(a/8)+5 = a := by omega
        rw [he] at h
        exact List.mem_append_left _ h
      · right; left
        have h := pairs_mem_right (fun j => 8*(r-j)+3) (fun j => 8*j+6)
          (r := r) (j := a/8) (by omega)
        have he : 8*(a/8)+6 = a := by omega
        rw [he] at h
        exact List.mem_append_left _ h
      · right; right; right
        have h := pairs_mem_left (fun j => 8*(r-j)-1) (fun j => 8*j+10)
          (r := r) (j := r-a/8-1) (by omega)
        have he : 8*(r-(r-a/8-1))-1 = a := by omega
        rw [he] at h
        exact List.mem_cons_of_mem _ h
    simpa only [digits, List.mem_append, or_assoc] using hc
  · simp [digits, blockA, blockB, blockC, blockD, pairs_length]
    omega

def form (b : ℤ) (r : ℕ) (c : ℤ) : ℤ :=
  c*(b^2-1)*((b^2)^r-1) + (8*b-8)*((r:ℤ)*(b^2-1)*(b^2)^r-b^2*((b^2)^r-1))

theorem pairs_eval (b : ℤ) (r : ℕ) (f g : ℕ → ℕ) (c : ℤ)
    (h : ∀ j < r, (f j : ℤ) + b*g j = c + (8*b-8)*j) :
    (b^2-1)^2 * Nat.ofDigits b (pairs f g r) = form b r c := by
  rw [pairs_value]
  have he : (∑ j ∈ Finset.range r, ((f j : ℤ) + b*g j)*(b^2)^j) =
      ∑ j ∈ Finset.range r, (c+(8*b-8)*j)*(b^2)^j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [h j (Finset.mem_range.mp hj)]
  rw [he]
  exact affine_sum (b^2) c (8*b-8) r

theorem values (b : ℤ) (r : ℕ) :
    (b^2-1)^2 * Nat.ofDigits b (blockA r) = 2*(b^2-1)^2 + b*form b r (8*r+9*b) ∧
    (b^2-1)^2 * Nat.ofDigits b (blockB r) = form b r (8*r+3+6*b)+3*(b^2)^r*(b^2-1)^2 ∧
    (b^2-1)^2 * Nat.ofDigits b (blockC r) = form b r (8*r+4+5*b)+4*(b^2)^r*(b^2-1)^2 ∧
    (b^2-1)^2 * Nat.ofDigits b (blockD r) = (b^2-1)^2 + b*form b r (8*r-1+10*b) := by
  have ha := pairs_eval b r (fun j => 8*(r-j)) (fun j => 8*j+9) (8*r+9*b) (by
    intro j hj
    push_cast [Nat.cast_sub (by omega : j ≤ r)]
    ring)
  have hb := pairs_eval b r (fun j => 8*(r-j)+3) (fun j => 8*j+6) (8*r+3+6*b) (by
    intro j hj
    push_cast [Nat.cast_sub (by omega : j ≤ r)]
    ring)
  have hc := pairs_eval b r (fun j => 8*(r-j)+4) (fun j => 8*j+5) (8*r+4+5*b) (by
    intro j hj
    push_cast [Nat.cast_sub (by omega : j ≤ r)]
    ring)
  have hd := pairs_eval b r (fun j => 8*(r-j)-1) (fun j => 8*j+10) (8*r-1+10*b) (by
    intro j hj
    push_cast [Nat.cast_sub (by omega : 1 ≤ 8*(r-j)), Nat.cast_sub (by omega : j ≤ r)]
    ring)
  simp only [blockA, blockB, blockC, blockD, digits_append, pairs_length,
    Nat.ofDigits, mul_zero, add_zero, pow_mul]
  constructor
  · linear_combination b*ha
  constructor
  · linear_combination hb
  constructor
  · linear_combination hc
  · linear_combination b*hd

theorem digit_identity (r : ℕ) :
    let b : ℤ := 8*r+6
    let q := b^(2*r+1)
    (b+1)^2 * Nat.ofDigits b (digits r) =
      ((b-1)*(q^2-1)-(b+1)*q) * ((b-1)*(q^2-1)-(b+1)*q+b+1) := by
  dsimp only
  let b : ℤ := 8*r+6
  let q := b^(2*r+1)
  change (b+1)^2 * Nat.ofDigits b (digits r) =
    ((b-1)*(q^2-1)-(b+1)*q) * ((b-1)*(q^2-1)-(b+1)*q+b+1)
  obtain ⟨ha, hb, hc, hd⟩ := values b r
  have hla : (blockA r).length = 2*r+1 := by simp [blockA, pairs_length]
  have hlb : (blockB r).length = 2*r+1 := by simp [blockB, pairs_length]
  have hlc : (blockC r).length = 2*r+1 := by simp [blockC, pairs_length]
  have hv : Nat.ofDigits b (digits r) = Nat.ofDigits b (blockA r) +
      q * Nat.ofDigits b (blockB r) + q^2 * Nat.ofDigits b (blockC r) +
      q^3 * Nat.ofDigits b (blockD r) := by
    simp only [digits, digits_append, List.length_append, hla, hlb, hlc, pow_add]
    dsimp [q]
    ring
  have hs : (b^2-1)^2 * Nat.ofDigits b (digits r) =
      2*(b^2-1)^2 + b*form b r (8*r+9*b) +
      q*(form b r (8*r+3+6*b)+3*(b^2)^r*(b^2-1)^2) +
      q^2*(form b r (8*r+4+5*b)+4*(b^2)^r*(b^2-1)^2) +
      q^3*((b^2-1)^2+b*form b r (8*r-1+10*b)) := by
    rw [hv]
    linear_combination ha + q*hb + q^2*hc + q^3*hd
  have hq : q = b*(b^2)^r := by
    dsimp [q]
    rw [pow_add, pow_one, pow_mul]
    ring
  have hid : (b^2-1)^2 * ((b+1)^2 * Nat.ofDigits b (digits r) -
      ((b-1)*(q^2-1)-(b+1)*q) * ((b-1)*(q^2-1)-(b+1)*q+b+1)) = 0 := by
    rw [hq] at hs ⊢
    dsimp only [form, b] at hs ⊢
    linear_combination (8*(r:ℤ)+7)^2 * hs
  have hn : (b^2-1)^2 ≠ 0 := by
    have hr : (0:ℤ) ≤ r := Nat.cast_nonneg r
    have hpos : 0 < b^2-1 := by dsimp [b]; nlinarith
    exact pow_ne_zero _ hpos.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hn)

theorem witness_scaled (b q : ℕ) (hb : 6 ≤ b) (hq : b ≤ q)
    (hd : b+1 ∣ q^2-1) :
    let m : ℕ := (b-1)*(q^2-1)/(b+1)-q
    ((b:ℤ)+1)*(m:ℤ) = ((b:ℤ)-1)*((q:ℤ)^2-1)-((b:ℤ)+1)*q := by
  let a := (b-1)*(q^2-1)/(b+1)
  have hb1 : 1 ≤ b := by omega
  have hq1 : 1 ≤ q^2 := by nlinarith
  have hd' : b+1 ∣ (b-1)*(q^2-1) := dvd_mul_of_dvd_right hd _
  have he : a*(b+1) = (b-1)*(q^2-1) := Nat.div_mul_cancel hd'
  have hlarge : q*(b+1) ≤ (b-1)*(q^2-1) := by
    have h2 : 2*q ≤ q^2-1 := by
      nlinarith [Nat.mul_le_mul_right q (show 3 ≤ q by omega), Nat.sub_add_cancel hq1]
    have h3 := Nat.mul_le_mul_left (b-1) h2
    have h4 := Nat.mul_le_mul_left q (show b+1 ≤ 2*(b-1) by omega)
    nlinarith
  have hqa : q ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < b+1)).mpr hlarge
  have hez := congrArg (fun n : ℕ => (n:ℤ)) he
  push_cast [Nat.cast_sub hb1, Nat.cast_sub hq1] at hez
  change ((b:ℤ)+1)*((a-q:ℕ):ℤ) = _
  rw [Nat.cast_sub hqa]
  linear_combination hez

theorem good (r : ℕ) :
    let b := 8*r+6
    let q := b^(2*r+1)
    OMA.S_oeis_a382055.Good b ((b-1)*(q^2-1)/(b+1)-q) := by
  let b := 8*r+6
  let q := b^(2*r+1)
  let m := (b-1)*(q^2-1)/(b+1)-q
  change OMA.S_oeis_a382055.Good b m
  have hb : 6 ≤ b := by dsimp [b]; omega
  have hq : b ≤ q := le_self_pow₀ (by omega) (by omega)
  have hd1 : b+1 ∣ b^2-1 := by
    refine ⟨b-1, ?_⟩
    have hb1 : 1 ≤ b := by omega
    have hb2 : 1 ≤ b^2 := by nlinarith
    nlinarith [Nat.sub_add_cancel hb1, Nat.sub_add_cancel hb2]
  have hd : b+1 ∣ q^2-1 := by
    have h := hd1.trans (Nat.sub_one_dvd_pow_sub_one (b^2) (2*r+1))
    simpa only [q, ← pow_mul, Nat.mul_comm 2] using h
  have hm := witness_scaled b q hb hq hd
  change ((b:ℤ)+1)*(m:ℤ) = ((b:ℤ)-1)*((q:ℤ)^2-1)-((b:ℤ)+1)*q at hm
  have hi := digit_identity r
  dsimp only at hi
  have hbc : (b:ℤ) = 8*(r:ℤ)+6 := by dsimp [b]
  have hqc : (q:ℤ) = (b:ℤ)^(2*r+1) := by dsimp [q]
  rw [← hbc, ← hqc] at hi
  have hz : Nat.ofDigits (b:ℤ) (digits r) = (m:ℤ)*((m:ℤ)+1) := by
    have hbn : ((b:ℤ)+1)^2 ≠ 0 := by positivity
    apply (mul_left_cancel₀ hbn)
    calc
      ((b:ℤ)+1)^2 * Nat.ofDigits (b:ℤ) (digits r) = _ := hi
      _ = ((b:ℤ)+1)^2*((m:ℤ)*((m:ℤ)+1)) := by rw [← hm]; ring
  have hn : Nat.ofDigits b (digits r) = m*(m+1) := by
    apply Int.natCast_inj.mp
    rw [cast_digits, hz]
    push_cast
    rfl
  have hp : (digits r).Perm (List.range' 1 (b-2)) := by
    have he : b-2 = 8*r+4 := by dsimp [b]; omega
    rw [he]
    exact digits_perm r
  have hbounds : ∀ d ∈ digits r, 1 ≤ d ∧ d < b := by
    intro d hd
    have h := List.mem_range'_1.mp (hp.mem_iff.mp hd)
    omega
  unfold OMA.S_oeis_a382055.Good
  rw [← hn, Nat.digits_ofDigits b (by omega) (digits r)
    (fun d hd => (hbounds d hd).2)
    (fun h => Nat.ne_of_gt (hbounds _ (List.getLast_mem h)).1)]
  exact hp

end A382055

theorem OMA.solution : OMA.R_oeis_a382055_R1_H3_R1.H1 := by
  intro r
  exact A382055.good r

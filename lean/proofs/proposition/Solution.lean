import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro i k hi _
  have telescope (j : ℕ) :
      fibBlock i j + Nat.fib (i-1) * Nat.fib i = Nat.fib (i+j-1) * Nat.fib (i+j) := by
    induction j with
    | zero => simp [fibBlock]
    | succ j ih =>
      have h : i + j - 1 + 1 = i + j := by omega
      have h' : i + j - 1 + 2 = i + (j + 1) := by omega
      have recur : Nat.fib (i+(j+1)) = Nat.fib (i+j) + Nat.fib (i+j-1) := by
        simpa only [h, h', Nat.add_comm] using (Nat.fib_add_two (n := i+j-1))
      rw [show fibBlock i (j+1) = fibBlock i j + Nat.fib (i+j)^2 by
        simp only [fibBlock, Finset.sum_range_succ]]
      rw [show i+(j+1)-1 = i+j by omega, recur]
      calc
        _ = (fibBlock i j + Nat.fib (i-1) * Nat.fib i) + Nat.fib (i+j)^2 := by ac_rfl
        _ = _ := by rw [ih]; ring
  exact telescope k

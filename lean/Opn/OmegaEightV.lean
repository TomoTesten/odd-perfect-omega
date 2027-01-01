import Opn.OmegaV
import Opn.CertsK7V.A0

/-!
# ω ≥ 8 from the smaller k = 7 certificate

Same statement as `Opn.odd_perfect_omega_ge_eight`, with the k = 7 certificate generated with the
extended VR rule (open special prime `≡ -1 (mod r)`) and without SKIPFIX: 455,471 nodes in 74 tasks.
-/

theorem Opn.odd_perfect_omega_ge_eight_v (N : ℕ) (ho : Odd N) (hp : N.Perfect) :
    8 ≤ N.primeFactors.card := by
  have h7 := Opn.odd_perfect_omega_ge_seven_v N ho hp
  have h := Opn.Cert.CertsK7V.T0.omega_ne N ho hp
  omega

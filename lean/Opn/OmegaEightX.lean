import Opn.OmegaV
import Opn.CertsK7X.A0

/-!
# ω ≥ 8 from the k = 7 certificate with the newer rules

Same statement as `Opn.odd_perfect_omega_ge_eight`. The k = 7 certificate uses the non-Fermat
valuation rule (VRN), the level and two-witness bounds, and the window rule (WIN):
62,334 nodes in 45 tasks (settings in `generator/settings_k7x.txt`).
-/

theorem Opn.odd_perfect_omega_ge_eight_x (N : ℕ) (ho : Odd N) (hp : N.Perfect) :
    8 ≤ N.primeFactors.card := by
  have h7 := Opn.odd_perfect_omega_ge_seven_v N ho hp
  have h := Opn.Cert.CertsK7X.T0.omega_ne N ho hp
  omega

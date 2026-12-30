/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Divisibility.TensorProducts.Ribbon
public import LeanK6.TensorNorms.Filtrations.Partial
public import LeanK6.Divisibility.TensorProducts.Trace
public import LeanK6.TensorNorms.WordNorms.Forget
public import LeanK6.Algebra.Double.Split

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Descent of exterior bounds to ordinary E-morphisms
-/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}


variable {N : ℕ} (Q : Central b hb N)

  (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=HE)))
  (R : Q.Ribbon hs)
  {m : ℕ} {s : Fin m → ℕ}
  (e : HE ≃ₐ[Local p] SplitAlg (Local p) s)

namespace Cover

def Carries (M : Forgotten be hbe) : Prop :=
  ∀ {U V : Letter.{0} (times t t) (read be)} (u : Form be hbe U) (v : Form be hbe V)
    (r : WithTop ℝ) (F : Matrix V.V U.V (Local p)),
    (assign be hbe A u).Allows Q (assign be hbe A v) r F → M.Cost u v F r

include R e in
theorem lower :
    ∃ M : Forgotten be hbe, M.Ribbon hse ∧ Carries be hbe Q A M := by
  obtain ⟨n,d,hd,u,z,γ⟩ := Block.split.{0} b hb hs
  obtain ⟨n',d',hd',u',z',Γ⟩ := Block.split.{0} be hbe hse
  let T := joint be hbe Q γ Γ A
  have hT : T.Ribbon hse := joint_ribbon be hbe Q γ Γ A hse R
  obtain ⟨M,hM⟩ := Central.forget_of_chart Γ T hT (fun U V => tracePerfect be hbe e U.R V.R)
  refine ⟨M,hM.ribbon hT,?_⟩
  intro U V a c r F h
  obtain ⟨hf,hg⟩ := ((assign be hbe A a).allows_iff Q (assign be hbe A c) r F).mp h
  exact ⟨hf.1,hg.trans (hM a c ⟨F,hf⟩)⟩

include hbe hse in
theorem cover_exists (U : Letter.{0} (times t t) (read be)) :
    Nonempty (Cover hb hs he U) := by
  obtain ⟨n,d,hd,u,z,γ⟩ := Block.split.{0} b hb hs
  let := hd
  let ea := divided b hb hs be hbe he u
  obtain ⟨w,Γ⟩ := Block.realizes.{0} be hbe hse (splitBasis ea) (split_fits ea)
  exact ⟨any hbe u γ Γ U⟩



end Cover
end LeanK6.TraceBounds.External

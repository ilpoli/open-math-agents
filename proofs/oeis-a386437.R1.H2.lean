import OMAReductions.R_oeis_a386437_R1

-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-!
# Distinct prime values of the alternating Collatz sum have density zero

The proof does not assume the Collatz conjecture. For converging trajectories
a balanced meeting cancels the entire tail of the alternating sums. Two
four-step identities force a change of residue for at least one of two pairs.
Steering and binary lifting give a positive fraction of such switches inside
every binary refinement of every residue class modulo m, for m coprime to 6.

An extremal argument for the discrepancy of sets of residues gives a uniform
sieve on the basin of 1, without assuming that this basin has natural density.
Outside that basin the sum in the statement equals the starting value.

The first part below adapts the balanced coalescence result of Said Duran.
The application to alternating sums begins in namespace AlternatingSieve.
-/

/- Source for the balanced meeting theorem below: Omar Javier Said Duran,
Formal proofs in Lean 4 of conjectures of Gao, Garner and Wu on consecutive
integers in the Collatz problem, v1.0.0, September 2026.
https://doi.org/10.5281/zenodo.23003500
Modified for a single-file proof. Only the dependencies through the shortcut
fusion estimate are included. Imports, printing commands and options are
adapted to the target toolchain. Reloj and Lagartijas use the earlier Lean 4.33.1 tactic port. Spacing avoids notation conflicts. Original licensing follows.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

-- Adapted from cadena_completa.lean (Said Duran).
section
/- Cadena absorbente completa y dominación normalizada universal.
   Certifica E1/C1 algebraica, incluidos k=0,1, signos y cementerio.
   La esperanza y el transporte de medida no están formalizados aquí. -/
namespace CadenaCompletaGao

def mag (c : Int) : Int := if c < 0 then -c else c

theorem mag_no_negativa (c : Int) : 0 <= mag c := by
  unfold mag
  split <;> omega

theorem mag_mag (c : Int) : mag (mag c) = mag c := by
  have h := mag_no_negativa c
  change (if mag c < 0 then -(mag c) else mag c) = mag c
  rw [if_neg (by omega)]

def coef : Nat → Int
  | 0 => 1
  | k+1 => 3*coef k

theorem coef_positivo : ∀ k, 1 <= coef k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih => simp only [coef]; omega

theorem coef_impar : ∀ k, coef k % 2 = 1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih => simp only [coef]; omega

theorem coef_es_potencia : ∀ k, coef k = (3 : Int)^k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [coef, ih, Int.pow_succ]; rw [Int.mul_comm]

-- Tras dividir por 2*p*q>0, esta es |d|/q <= ((1+2*b)/2)*|c|/p+1/2.
def Dominado (p c q d b : Int) : Prop :=
  2*mag d*p <= (1+2*b)*mag c*q+p*q

theorem compartido_par (p c d : Int) (hp : 1 <= p) (hd : 2*d=c) :
    Dominado p c p d 0 := by
  have hc : 2*mag d = mag c := by unfold mag; split <;> split <;> omega
  have hp2 : 0 <= p*p := Int.mul_nonneg (by omega) (by omega)
  simp only [Dominado, Int.mul_zero, Int.add_zero, Int.one_mul]
  rw [hc]
  omega

theorem compartido_impar (p c d : Int) (hp : 1 <= p)
    (hd : 2*d=3*c+1-p) : Dominado p c p d 1 := by
  have hc : 2*mag d <= 3*mag c+p := by
    unfold mag
    split <;> split <;> omega
  have hmul := Int.mul_le_mul_of_nonneg_right hc (show 0 <= p by omega)
  unfold Dominado
  grind

theorem ascenso (p c d : Int) (hp : 1 <= p)
    (hd : 2*d=3*c+1) : Dominado p c (3*p) d 0 := by
  have hc : 2*mag d <= 3*mag c+3*p := by
    unfold mag
    split <;> split <;> omega
  have hmul := Int.mul_le_mul_of_nonneg_right hc (show 0 <= p by omega)
  unfold Dominado
  grind

theorem descenso (p c d : Int) (hp : 1 <= p)
    (hd : 2*d=c-p) : Dominado (3*p) c p d 1 := by
  have hc : 2*mag d <= mag c+p := by
    unfold mag
    split <;> split <;> omega
  have hmul := Int.mul_le_mul_of_nonneg_right hc (show 0 <= 3*p by omega)
  unfold Dominado
  grind

theorem vuelco (c d : Int) (hd : 2*d=1-3*c) :
    Dominado 1 c 3 d 1 := by
  unfold Dominado mag
  split <;> split <;> omega

inductive Estado where
  | fusion
  | vivo (k : Nat) (c : Int)
deriving DecidableEq

def paso : Estado → Bool → Estado
  | .fusion, _ => .fusion
  | .vivo 0 c, b =>
      if c%2=0 then .vivo 0 (if b then 3*c/2 else c/2)
      else .vivo 1 (if b then (1-3*c)/2 else (3*c+1)/2)
  | .vivo (k+1) c, b =>
      if c%2=0 then .vivo (k+1) (if b then (3*c+1-coef (k+1))/2 else c/2)
      else if b then
        match k with
        | 0 => if c=1 then .fusion else .vivo 0 (mag ((c-1)/2))
        | j+1 => .vivo (j+1) ((c-coef (j+1))/2)
      else .vivo (k+2) ((3*c+1)/2)

def datos : Estado → Int × Int
  | .fusion => (1,0)
  | .vivo k c => (coef k,c)

def bitInt (b : Bool) : Int := if b then 1 else 0

theorem dominacion_cadena (z : Estado) (b : Bool) :
    Dominado (datos z).1 (datos z).2
      (datos (paso z b)).1 (datos (paso z b)).2 (bitInt b) := by
  cases z with
  | fusion => cases b <;> simp [Dominado, datos, paso, bitInt, mag]
  | vivo k c =>
    cases k with
    | zero =>
      by_cases hc : c%2=0
      · cases b with
        | false =>
          simp only [paso, hc, if_true, Bool.false_eq_true, if_false, datos, coef, bitInt]
          exact compartido_par 1 c (c/2) (by omega) (by omega)
        | true =>
          simp only [paso, hc, if_true, datos, coef, bitInt]
          exact compartido_impar 1 c (3*c/2) (by omega) (by omega)
      · cases b with
        | false =>
          simp only [paso, hc, if_false, Bool.false_eq_true, datos, coef, bitInt]
          exact ascenso 1 c ((3*c+1)/2) (by omega) (by omega)
        | true =>
          simp only [paso, hc, if_false, if_true, datos, coef, bitInt]
          exact vuelco c ((1-3*c)/2) (by omega)
    | succ k =>
      have hp := coef_positivo (k+1)
      have hi := coef_impar (k+1)
      by_cases hc : c%2=0
      · cases b with
        | false =>
          simp only [paso, hc, if_true, Bool.false_eq_true, if_false, datos, bitInt]
          exact compartido_par _ c (c/2) hp (by omega)
        | true =>
          simp only [paso, hc, if_true, datos, bitInt]
          exact compartido_impar _ c _ hp (by omega)
      · cases b with
        | false =>
          simp only [paso, hc, if_false, Bool.false_eq_true, datos, bitInt]
          change Dominado (coef (k+1)) c (3*coef (k+1)) ((3*c+1)/2) 0
          exact ascenso _ c _ hp (by omega)
        | true =>
          cases k with
          | zero =>
            by_cases hf : c=1
            · subst c
              simp [Dominado, datos, paso, coef, bitInt, mag]
            · simp only [paso, hc, hf, if_false, if_true, datos, coef, bitInt]
              have hd := descenso 1 c ((c-1)/2) (by omega) (by omega)
              unfold Dominado at hd ⊢
              rw [mag_mag]
              exact hd
          | succ j =>
            have hpi := coef_impar (j+1)
            simp only [paso, hc, if_false, if_true, datos, bitInt]
            change Dominado (3*coef (j+1)) c (coef (j+1)) ((c-coef (j+1))/2) 1
            exact descenso _ c _ (coef_positivo (j+1)) (by omega)

end CadenaCompletaGao
end

-- Adapted from Momentos.lean (Said Duran).
section
/-!
Promedios finitos bajo bits justos, con la cadena completa absorbente.
No se sustituye un tiempo determinista por una parada aleatoria.
-/

noncomputable section

namespace MomentosGao

def promedio {S : Type} (paso : S → Bool → S) (f : S → ℝ) : ℕ → S → ℝ
  | 0, z => f z
  | n+1, z => (promedio paso f n (paso z false) +
      promedio paso f n (paso z true)) / 2

/- Lista con multiplicidades: dos palabras que llegan al mismo estado
siguen contando dos veces. -/
def hojas {S : Type} (paso : S → Bool → S) : ℕ → S → List S
  | 0, z => [z]
  | n+1, z => hojas paso n (paso z false) ++ hojas paso n (paso z true)

theorem numero_hojas {S : Type} (paso : S → Bool → S) (n : ℕ) (z : S) :
    (hojas paso n z).length = 2^n := by
  induction n generalizing z with
  | zero => simp [hojas]
  | succ n ih => simp [hojas, ih, pow_succ]; omega

theorem promedio_hojas {S : Type} (paso : S → Bool → S) (f : S → ℝ)
    (n : ℕ) (z : S) :
    promedio paso f n z = ((hojas paso n z).map f).sum / (2:ℝ)^n := by
  induction n generalizing z with
  | zero => simp [promedio, hojas]
  | succ n ih =>
    simp only [promedio, hojas, List.map_append, List.sum_append, ih, pow_succ]
    ring

theorem promedio_mono {S : Type} (paso : S → Bool → S)
    (f g : S → ℝ) (h : ∀ z, f z  ≤  g z) (n : ℕ) (z : S) :
    promedio paso f n z  ≤  promedio paso g n z := by
  induction n generalizing z with
  | zero => exact h z
  | succ n ih =>
    simp only [promedio]
    have h0 := ih (paso z false)
    have h1 := ih (paso z true)
    linarith

theorem promedio_constante {S : Type} (paso : S → Bool → S)
    (c : ℝ) (n : ℕ) (z : S) : promedio paso (fun _ => c) n z = c := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [promedio, ih]

theorem promedio_escalar {S : Type} (paso : S → Bool → S)
    (f : S → ℝ) (c : ℝ) (n : ℕ) (z : S) :
    promedio paso (fun x => c * f x) n z = c * promedio paso f n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [promedio, ih]; ring

theorem raiz_rama (x y r : ℝ) (hx : 0  ≤  x) (hr : 0  ≤  r)
    (ha : 0  ≤  r^2 - y) :
    Real.sqrt (y*x+1/2)  ≤  r*Real.sqrt x+1 := by
  have hs := Real.sqrt_nonneg x
  have hsq := Real.sq_sqrt hx
  have hm := mul_nonneg ha hx
  have hp := mul_nonneg hr hs
  have hprod : (r*Real.sqrt x)^2 = r^2*x := by rw [mul_pow, hsq]
  apply (Real.sqrt_le_left (by nlinarith : 0  ≤  r*Real.sqrt x+1)).2
  nlinarith [sq_nonneg (r*Real.sqrt x)]

theorem deriva_raiz {S : Type} (paso : S → Bool → S) (u : S → ℝ)
    (hu : ∀ z, 0  ≤  u z)
    (h0 : ∀ z, u (paso z false)  ≤  (1/2)*u z+1/2)
    (h1 : ∀ z, u (paso z true)  ≤  (3/2)*u z+1/2) (z : S) :
    (Real.sqrt (u (paso z false)) + Real.sqrt (u (paso z true)))/2  ≤ 
      (31/32)*Real.sqrt (u z)+1 := by
  have a := (Real.sqrt_le_sqrt (h0 z)).trans
    (raiz_rama (u z) (1/2) (91/128) (hu z) (by norm_num) (by norm_num))
  have b := (Real.sqrt_le_sqrt (h1 z)).trans
    (raiz_rama (u z) (3/2) (157/128) (hu z) (by norm_num) (by norm_num))
  linarith

theorem momento_arbol {S : Type} (paso : S → Bool → S) (v : S → ℝ)
    (hd : ∀ z, (v (paso z false)+v (paso z true))/2  ≤  (31/32)*v z+1)
    (n : ℕ) (z : S) :
    promedio paso v n z  ≤  (31/32:ℝ)^n*v z+32*(1-(31/32:ℝ)^n) := by
  induction n generalizing z with
  | zero => simp [promedio]
  | succ n ih =>
    have h0 := ih (paso z false)
    have h1 := ih (paso z true)
    have hp : 0  ≤  (31/32:ℝ)^n := pow_nonneg (by norm_num) n
    have hm := mul_le_mul_of_nonneg_left (hd z) hp
    simp only [promedio, pow_succ]
    nlinarith

open CadenaCompletaGao

def tamano (z : Estado) : ℝ := (mag (datos z).2 : ℝ) / ((datos z).1 : ℝ)

theorem denominador_positivo (z : Estado) : (0 : ℝ) < ((datos z).1 : ℝ) := by
  cases z with
  | fusion => norm_num [datos]
  | vivo k c =>
    have h := coef_positivo k
    change (0 : ℝ) < (coef k : ℝ)
    exact_mod_cast (show (0 : ℤ) < coef k by omega)

theorem tamano_no_negativo (z : Estado) : 0  ≤  tamano z := by
  apply div_nonneg
  · exact_mod_cast mag_no_negativa (datos z).2
  · exact le_of_lt (denominador_positivo z)

theorem dominacion_real (z : Estado) (b : Bool) :
    tamano (paso z b)  ≤  ((1+2*(bitInt b : ℝ))/2)*tamano z+1/2 := by
  have hp := denominador_positivo z
  have hq := denominador_positivo (paso z b)
  have hd := dominacion_cadena z b
  unfold Dominado at hd
  have hr : (2 : ℝ)*(mag (datos (paso z b)).2 : ℝ)*((datos z).1 : ℝ)  ≤ 
      (1+2*(bitInt b : ℝ))*(mag (datos z).2 : ℝ)*((datos (paso z b)).1 : ℝ)+
      ((datos z).1 : ℝ)*((datos (paso z b)).1 : ℝ) := by exact_mod_cast hd
  unfold tamano
  apply (div_le_iff₀ hq).2
  apply (mul_le_mul_iff_left₀ (show 0 < 2*((datos z).1 : ℝ) by linarith)).mp
  convert hr using 1 <;> first | rfl | field_simp [ne_of_gt hp]

theorem momento_cadena (n : ℕ) (z : Estado) :
    promedio paso (fun x => Real.sqrt (tamano x)) n z  ≤ 
      (31/32:ℝ)^n*Real.sqrt (tamano z)+32*(1-(31/32:ℝ)^n) := by
  apply momento_arbol
  apply deriva_raiz paso tamano tamano_no_negativo
  · intro x
    have h := dominacion_real x false
    norm_num [bitInt] at h ⊢
    exact h
  · intro x
    have h := dominacion_real x true
    norm_num [bitInt] at h ⊢
    exact h

theorem momento_raiz (n : ℕ) :
    promedio paso (fun x => Real.sqrt (tamano x)) n (.vivo 0 1)  ≤  32 := by
  have h := momento_cadena n (.vivo 0 1)
  have hp : 0  ≤  (31/32:ℝ)^n := pow_nonneg (by norm_num) n
  have hr : tamano (.vivo 0 1) = 1 := by norm_num [tamano, datos, coef, mag]
  rw [hr, Real.sqrt_one, mul_one] at h
  linarith

noncomputable def indicador (U : ℝ) (z : Estado) : ℝ :=
  if U < tamano z then 1 else 0

theorem markov_puntual (U : ℝ) (z : Estado) :
    Real.sqrt U * indicador U z  ≤  Real.sqrt (tamano z) := by
  unfold indicador
  split
  · rename_i h
    simpa using Real.sqrt_le_sqrt (le_of_lt h)
  · simp [Real.sqrt_nonneg]

theorem cola_nivel (n : ℕ) (U : ℝ) :
    Real.sqrt U * promedio paso (indicador U) n (.vivo 0 1)  ≤  32 := by
  rw [← promedio_escalar]
  exact (promedio_mono paso _ _ (markov_puntual U) n (.vivo 0 1)).trans
    (momento_raiz n)

def acumulado {S : Type} (paso : S → Bool → S) (f : S → ℝ)
    (n : ℕ) (z : S) : ℝ := ∑ t ∈ Finset.range (n+1), promedio paso f t z

theorem acumulado_sucesor {S : Type} (paso : S → Bool → S) (f : S → ℝ)
    (n : ℕ) (z : S) :
    acumulado paso f (n+1) z = f z+
      (acumulado paso f n (paso z false)+acumulado paso f n (paso z true))/2 := by
  unfold acumulado
  rw [Finset.sum_range_succ']
  simp only [promedio]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  ring

theorem indicador_no_negativo (U : ℝ) (z : Estado) : 0  ≤  indicador U z := by
  unfold indicador
  split <;> norm_num

theorem promedio_no_negativo {S : Type} (paso : S → Bool → S) (f : S → ℝ)
    (hf : ∀ z, 0  ≤  f z) (n : ℕ) (z : S) : 0  ≤  promedio paso f n z := by
  have h := promedio_mono paso (fun _ => 0) f hf n z
  simpa [promedio_constante] using h

theorem acumulado_no_negativo (U : ℝ) (n : ℕ) (z : Estado) :
    0  ≤  acumulado paso (indicador U) n z := by
  apply Finset.sum_nonneg
  intro t _
  exact promedio_no_negativo paso _ (indicador_no_negativo U) t z

/- Probabilidad de superar U en alguno de los instantes 0,...,n.
La rama que ya superó U cuenta como éxito independientemente de su futuro. -/
noncomputable def alcanza (U : ℝ) : ℕ → Estado → ℝ
  | 0, z => indicador U z
  | n+1, z => if U < tamano z then 1 else
      (alcanza U n (paso z false)+alcanza U n (paso z true))/2

def paso_marcado (U : ℝ) (w : Estado × Bool) (b : Bool) : Estado × Bool :=
  (paso w.1 b, w.2 || decide (U < tamano (paso w.1 b)))

def peso_marcado (w : Estado × Bool) : ℝ := if w.2 then 1 else 0

theorem marcado_persiste (U : ℝ) (n : ℕ) (z : Estado) :
    promedio (paso_marcado U) peso_marcado n (z,true) = 1 := by
  induction n generalizing z with
  | zero => simp [promedio, peso_marcado]
  | succ n ih => simp [promedio, paso_marcado, ih]

theorem alcanza_promedio (U : ℝ) (n : ℕ) (z : Estado) :
    alcanza U n z = promedio (paso_marcado U) peso_marcado n
      (z, decide (U < tamano z)) := by
  induction n generalizing z with
  | zero => simp [alcanza, promedio, peso_marcado, indicador]
  | succ n ih =>
    by_cases hz : U < tamano z
    · simp [alcanza, hz, marcado_persiste]
    · simp [alcanza, hz, promedio, paso_marcado, ← ih]

theorem suma_marcados (l : List (Estado × Bool)) :
    (l.map peso_marcado).sum = ((l.filter (fun w => w.2)).length : ℝ) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    cases hb : w.2 <;> simp [peso_marcado, hb, ih, Nat.cast_add, add_comm]

theorem alcanza_conteo (U : ℝ) (n : ℕ) (z : Estado) :
    alcanza U n z =
      (((hojas (paso_marcado U) n (z, decide (U < tamano z))).filter
        (fun w => w.2)).length : ℝ) / (2:ℝ)^n := by
  rw [alcanza_promedio, promedio_hojas, suma_marcados]

theorem union_finita (U : ℝ) (n : ℕ) (z : Estado) :
    alcanza U n z  ≤  acumulado paso (indicador U) n z := by
  induction n generalizing z with
  | zero => simp [alcanza, acumulado, promedio]
  | succ n ih =>
    rw [acumulado_sucesor]
    have h0 := ih (paso z false)
    have h1 := ih (paso z true)
    have hnn0 := acumulado_no_negativo U n (paso z false)
    have hnn1 := acumulado_no_negativo U n (paso z true)
    by_cases hz : U < tamano z
    · simp only [alcanza, indicador, hz, if_true]
      linarith
    · simp only [alcanza, indicador, hz, if_false]
      linarith

theorem cola_maximo (n : ℕ) (U : ℝ) :
    Real.sqrt U * alcanza U n (.vivo 0 1)  ≤  32*((n:ℝ)+1) := by
  have hu := mul_le_mul_of_nonneg_left (union_finita U n (.vivo 0 1))
    (Real.sqrt_nonneg U)
  have hs : Real.sqrt U * acumulado paso (indicador U) n (.vivo 0 1)  ≤ 
      32*((n:ℝ)+1) := by
    unfold acumulado
    rw [Finset.mul_sum]
    calc
      _  ≤  ∑ t ∈ Finset.range (n+1), (32:ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        exact cola_nivel t U
      _ = _ := by simp; ring
  exact hu.trans hs

theorem envolvente_cf (h : ℕ) (hh : 1  ≤  h) :
    alcanza ((h:ℝ)^4) h (.vivo 0 1)  ≤  66/(h:ℝ) := by
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hhreal : (1:ℝ)  ≤  h := by exact_mod_cast hh
  have hs : Real.sqrt ((h:ℝ)^4) = (h:ℝ)^2 := by
    rw [show (h:ℝ)^4 = ((h:ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hc := cola_maximo h ((h:ℝ)^4)
  rw [hs] at hc
  apply (le_div_iff₀ hp).2
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith


end MomentosGao
end
end

-- Adapted from Maximos.lean (Said Duran).
section
/- Unión finita sobre cualquier árbol binario de estados, con multiplicidades.
   La hipótesis de momento es sólo a tiempos deterministas desde una raíz fija. -/

noncomputable section

namespace MaximosGao

open MomentosGao

variable {S : Type}

def indicador (u : S → ℝ) (U : ℝ) (s : S) : ℝ := if U < u s then 1 else 0

def cruce (paso : S → Bool → S) (u : S → ℝ) (U : ℝ) : ℕ → S → ℝ
  | 0, s => indicador u U s
  | n+1, s => if U < u s then 1 else
      (cruce paso u U n (paso s false)+cruce paso u U n (paso s true))/2

theorem indicador_no_negativo (u : S → ℝ) (U : ℝ) (s : S) :
    0  ≤  indicador u U s := by unfold indicador; split <;> norm_num

theorem union_finita (paso : S → Bool → S) (u : S → ℝ) (U : ℝ)
    (n : ℕ) (s : S) : cruce paso u U n s  ≤  acumulado paso (indicador u U) n s := by
  have hnn : ∀ m z, 0  ≤  acumulado paso (indicador u U) m z := by
    intro m z
    apply Finset.sum_nonneg
    intro t _
    exact promedio_no_negativo paso _ (indicador_no_negativo u U) t z
  induction n generalizing s with
  | zero => simp [cruce, acumulado, promedio]
  | succ n ih =>
    rw [acumulado_sucesor]
    have h0 := ih (paso s false)
    have h1 := ih (paso s true)
    have hn0 := hnn n (paso s false)
    have hn1 := hnn n (paso s true)
    by_cases hz : U < u s
    · simp only [cruce, indicador, hz, if_true]
      linarith
    · simp only [cruce, indicador, hz, if_false]
      linarith

theorem cola_nivel (paso : S → Bool → S) (u : S → ℝ) (U B : ℝ)
    (n : ℕ) (s : S) (hm : promedio paso (fun z => Real.sqrt (u z)) n s  ≤  B) :
    Real.sqrt U*promedio paso (indicador u U) n s  ≤  B := by
  have hp : ∀ z, Real.sqrt U*indicador u U z  ≤  Real.sqrt (u z) := by
    intro z
    unfold indicador
    split
    · rename_i hz
      simpa using Real.sqrt_le_sqrt (le_of_lt hz)
    · simp [Real.sqrt_nonneg]
  rw [← promedio_escalar]
  exact (promedio_mono paso _ _ hp n s).trans hm

theorem cola_maximo (paso : S → Bool → S) (u : S → ℝ) (U B : ℝ)
    (n : ℕ) (s : S)
    (hm : ∀ t, promedio paso (fun z => Real.sqrt (u z)) t s  ≤  B) :
    Real.sqrt U*cruce paso u U n s  ≤  B*((n:ℝ)+1) := by
  have hu := mul_le_mul_of_nonneg_left (union_finita paso u U n s) (Real.sqrt_nonneg U)
  have hs : Real.sqrt U*acumulado paso (indicador u U) n s  ≤  B*((n:ℝ)+1) := by
    unfold acumulado
    rw [Finset.mul_sum]
    calc
      _  ≤  ∑ t ∈ Finset.range (n+1), B := by
        apply Finset.sum_le_sum
        intro t _
        exact cola_nivel paso u U B t s (hm t)
      _ = _ := by simp; ring
  exact hu.trans hs

def paso_marcado (paso : S → Bool → S) (u : S → ℝ) (U : ℝ)
    (s : S × Bool) (b : Bool) : S × Bool :=
  (paso s.1 b, s.2 || decide (U < u (paso s.1 b)))

def peso_marcado (s : S × Bool) : ℝ := if s.2 then 1 else 0

theorem marcado_persiste (paso : S → Bool → S) (u : S → ℝ) (U : ℝ)
    (n : ℕ) (s : S) :
    promedio (paso_marcado paso u U) peso_marcado n (s,true) = 1 := by
  induction n generalizing s with
  | zero => simp [promedio, peso_marcado]
  | succ n ih => simp [promedio, paso_marcado, ih]

theorem cruce_promedio (paso : S → Bool → S) (u : S → ℝ) (U : ℝ)
    (n : ℕ) (s : S) : cruce paso u U n s =
      promedio (paso_marcado paso u U) peso_marcado n (s,decide (U < u s)) := by
  induction n generalizing s with
  | zero => simp [cruce, indicador, promedio, peso_marcado]
  | succ n ih =>
    by_cases hs : U < u s
    · simp [cruce, hs, marcado_persiste]
    · simp [cruce, hs, promedio, paso_marcado, ← ih]

theorem suma_marcados (l : List (S × Bool)) :
    (l.map peso_marcado).sum = ((l.filter (fun w => w.2)).length : ℝ) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    cases hb : w.2 <;> simp [peso_marcado, hb, ih, Nat.cast_add, add_comm]

theorem cruce_conteo (paso : S → Bool → S) (u : S → ℝ) (U : ℝ)
    (n : ℕ) (s : S) : cruce paso u U n s =
      (((hojas (paso_marcado paso u U) n (s, decide (U < u s))).filter
        (fun w => w.2)).length : ℝ) / (2:ℝ)^n := by
  rw [cruce_promedio, promedio_hojas, suma_marcados]

theorem cruce_dominado (paso : S → Bool → S) (u v : S → ℝ) (U : ℝ)
    (hi : ∀ s, indicador u U s  ≤  v s)
    (hd : ∀ s, (v (paso s false)+v (paso s true))/2  ≤  v s)
    (n : ℕ) (s : S) : cruce paso u U n s  ≤  v s := by
  induction n generalizing s with
  | zero => exact hi s
  | succ n ih =>
    by_cases hs : U < u s
    · simpa [cruce, indicador, hs] using hi s
    · have h0 := ih (paso s false)
      have h1 := ih (paso s true)
      have hpaso := hd s
      simp only [cruce, hs, if_false]
      linarith


end MaximosGao
end
end

-- Adapted from Resto.lean (Said Duran).
section
/-!
Resto aditivo de la primera excursión interior. La base sigue la cadena
original; una marca persistente apaga el término aditivo después de salir.
El resto y el producto siguen multiplicándose por el siguiente A.
-/

noncomputable section

namespace RestoGao

open CadenaCompletaGao MomentosGao

def factor (b : Bool) : ℝ := if b then 3/2 else 1/2

def coordenada (z : Estado) : ℝ := ((datos z).2 : ℝ) / ((datos z).1 : ℝ)

def interior : Estado → Bool
  | .vivo (_+2) _ => true
  | _ => false

def error_paso (z : Estado) (b : Bool) : ℝ :=
  coordenada (paso z b)-factor b*coordenada z

def ErrorEntero (p c q d b : ℤ) : Prop :=
  -(p*q)  ≤  2*d*p-(1+2*b)*c*q ∧ 2*d*p-(1+2*b)*c*q  ≤  p*q

theorem error_compartido_par (p c d : ℤ) (hp : 1  ≤  p) (hd : 2*d=c) :
    ErrorEntero p c p d 0 := by
  have hs := sq_nonneg p
  constructor <;> nlinarith [hd]

theorem error_compartido_impar (p c d : ℤ) (hp : 1  ≤  p)
    (hd : 2*d=3*c+1-p) : ErrorEntero p c p d 1 := by
  have hs := mul_nonneg (show 0  ≤  p by omega) (show 0  ≤  p-1 by omega)
  constructor <;> nlinarith [hd]

theorem error_ascenso (p c d : ℤ) (hp : 1  ≤  p)
    (hd : 2*d=3*c+1) : ErrorEntero p c (3*p) d 0 := by
  have hs := mul_nonneg (show 0  ≤  p by omega) (show 0  ≤  p-1 by omega)
  constructor <;> nlinarith [hd]

theorem error_descenso (p c d : ℤ) (hp : 1  ≤  p)
    (hd : 2*d=c-p) : ErrorEntero (3*p) c p d 1 := by
  have hs := sq_nonneg p
  constructor <;> nlinarith [hd]

theorem error_interior_entero (k : ℕ) (c : ℤ) (b : Bool) :
    ErrorEntero (coef (k+2)) c (datos (paso (.vivo (k+2) c) b)).1
      (datos (paso (.vivo (k+2) c) b)).2 (bitInt b) := by
  have hp := coef_positivo (k+2)
  have hi := coef_impar (k+2)
  by_cases hc : c%2=0
  · cases b with
    | false =>
      simp only [paso, hc, if_true, Bool.false_eq_true, if_false, datos, bitInt]
      exact error_compartido_par _ c (c/2) hp (by omega)
    | true =>
      simp only [paso, hc, if_true, datos, bitInt]
      exact error_compartido_impar (coef (k+2)) c ((3*c+1-coef (k+2))/2) hp (by omega)
  · cases b with
    | false =>
      simp only [paso, hc, if_false, Bool.false_eq_true, datos, bitInt]
      change ErrorEntero (coef (k+2)) c (3*coef (k+2)) ((3*c+1)/2) 0
      exact error_ascenso _ c _ hp (by omega)
    | true =>
      have hi1 := coef_impar (k+1)
      simp only [paso, hc, if_false, if_true, datos, bitInt]
      change ErrorEntero (3*coef (k+1)) c (coef (k+1)) ((c-coef (k+1))/2) 1
      exact error_descenso _ c _ (coef_positivo (k+1)) (by omega)

theorem error_interior_real (k : ℕ) (c : ℤ) (b : Bool) :
    |error_paso (.vivo (k+2) c) b|  ≤  1/2 := by
  let z := Estado.vivo (k+2) c
  let p : ℝ := ((datos z).1 : ℝ)
  let q : ℝ := ((datos (paso z b)).1 : ℝ)
  let x : ℝ := ((datos z).2 : ℝ)
  let y : ℝ := ((datos (paso z b)).2 : ℝ)
  have hp : 0 < p := denominador_positivo z
  have hq : 0 < q := denominador_positivo (paso z b)
  have hf : factor b = (1+2*(bitInt b:ℝ))/2 := by cases b <;> norm_num [factor, bitInt]
  have he := error_interior_entero k c b
  unfold ErrorEntero at he
  have hlo : -(p*q)  ≤  2*y*p-(1+2*(bitInt b:ℝ))*x*q := by
    dsimp only [p, q, x, y, z]
    exact_mod_cast he.1
  have hhi : 2*y*p-(1+2*(bitInt b:ℝ))*x*q  ≤  p*q := by
    dsimp only [p, q, x, y, z]
    exact_mod_cast he.2
  have hden : 0 < 2*p*q := by positivity
  have hid : error_paso z b =
      (2*y*p-(1+2*(bitInt b:ℝ))*x*q)/(2*p*q) := by
    change y/q-factor b*(x/p) = _
    rw [hf]
    field_simp
  rw [show Estado.vivo (k+2) c = z from rfl, hid, abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  apply abs_le.mpr
  constructor <;> nlinarith

def incremento (z : Estado) (b : Bool) : ℝ :=
  if interior z then error_paso z b else 0

theorem hijo_interior_o_salida (k : ℕ) (c : ℤ) (b : Bool) :
    interior (paso (.vivo (k+2) c) b)=true ∨
      ∃ d, paso (.vivo (k+2) c) b = .vivo 1 d := by
  cases k <;> cases b <;> by_cases hc : c%2=0 <;> simp [paso, hc, interior]

theorem incremento_acotado (z : Estado) (b : Bool) : |incremento z b|  ≤  1/2 := by
  cases z with
  | fusion => norm_num [incremento, interior]
  | vivo k c =>
    cases k with
    | zero => norm_num [incremento, interior]
    | succ k =>
      cases k with
      | zero => norm_num [incremento, interior]
      | succ k => simpa [incremento, interior] using error_interior_real k c b

structure EstadoW where
  base : Estado
  salio : Bool
  resto : ℝ
  producto : ℝ

def paso_w (s : EstadoW) (b : Bool) : EstadoW where
  base := paso s.base b
  salio := s.salio || !(interior (paso s.base b))
  resto := factor b*s.resto + if s.salio then 0 else incremento s.base b
  producto := factor b*s.producto

def inicial (c : ℤ) : EstadoW := ⟨.vivo 2 c, false, 0, 1⟩

theorem factor_no_negativo (b : Bool) : 0  ≤  factor b := by
  cases b <;> norm_num [factor]

theorem dominacion_resto (s : EstadoW) (b : Bool) :
    |(paso_w s b).resto|  ≤  factor b*|s.resto|+1/2 := by
  have he : |(if s.salio then 0 else incremento s.base b : ℝ)|  ≤  1/2 := by
    cases s.salio
    · exact incremento_acotado s.base b
    · norm_num
  change |factor b*s.resto + (if s.salio then 0 else incremento s.base b)|  ≤  _
  have ha := abs_add_le (factor b*s.resto) (if s.salio then 0 else incremento s.base b)
  rw [abs_mul, abs_of_nonneg (factor_no_negativo b)] at ha
  linarith

theorem momento_resto (n : ℕ) (c : ℤ) :
    promedio paso_w (fun s => Real.sqrt |s.resto|) n (inicial c)  ≤  32 := by
  have hd := deriva_raiz paso_w (fun s => |s.resto|) (fun _ => abs_nonneg _)
    (fun s => by simpa [factor] using dominacion_resto s false)
    (fun s => by simpa [factor] using dominacion_resto s true)
  have hm := momento_arbol paso_w (fun s => Real.sqrt |s.resto|) hd n (inicial c)
  have hp : 0  ≤  (31/32:ℝ)^n := pow_nonneg (by norm_num) n
  have hz : Real.sqrt |(inicial c).resto| = 0 := by simp [inicial]
  rw [hz, mul_zero, zero_add] at hm
  linarith

theorem maximo_resto (n : ℕ) (c : ℤ) (R : ℝ) :
    Real.sqrt R*MaximosGao.cruce paso_w (fun s => |s.resto|) R n (inicial c)  ≤ 
      32*((n:ℝ)+1) := by
  exact MaximosGao.cola_maximo paso_w (fun s => |s.resto|) R 32 n (inicial c)
    (fun t => momento_resto t c)

theorem coste_resto_ventana (H : ℕ) (c : ℤ) (Q : ℝ) (hQ : 0 < Q) :
    MaximosGao.cruce paso_w (fun s => |s.resto|)
      ((128*((H:ℝ)+1)*Q)^2) H (inicial c)  ≤  1/(4*Q) := by
  have h := maximo_resto H c ((128*((H:ℝ)+1)*Q)^2)
  rw [Real.sqrt_sq (by positivity)] at h
  apply (le_div_iff₀ (show 0 < 4*Q by positivity)).2
  apply (mul_le_mul_iff_left₀ (show 0 < 32*((H:ℝ)+1) by positivity)).mp
  nlinarith

def recorre {S : Type} (f : S → Bool → S) : List Bool → S → S
  | [], s => s
  | b::bs, s => recorre f bs (f s b)

def prefijo_interior : Estado → List Bool → Prop
  | _, [] => True
  | z, b::bs => interior z = true ∧ prefijo_interior (paso z b) bs

theorem base_recorre (bs : List Bool) (s : EstadoW) :
    (recorre paso_w bs s).base = recorre paso bs s.base := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => simpa [recorre, paso_w] using ih (paso_w s b)

theorem producto_recorre (bs : List Bool) (s : EstadoW) :
    (recorre paso_w bs s).producto = (bs.map factor).prod*s.producto := by
  induction bs generalizing s with
  | nil => simp [recorre]
  | cons b bs ih => simp only [recorre, ih, List.map_cons, List.prod_cons, paso_w]; ring

theorem salida_persiste (s : EstadoW) (b : Bool) (hs : s.salio=true) :
    (paso_w s b).salio=true := by simp [paso_w, hs]

theorem resto_continuacion (bs : List Bool) (s : EstadoW) (hs : s.salio=true) :
    (recorre paso_w bs s).resto = (bs.map factor).prod*s.resto := by
  induction bs generalizing s with
  | nil => simp [recorre]
  | cons b bs ih =>
    simp only [recorre, List.map_cons, List.prod_cons]
    rw [ih (paso_w s b) (salida_persiste s b hs)]
    simp [paso_w, hs]
    ring

theorem identidad_paso (s : EstadoW) (b : Bool) (u0 : ℝ)
    (hs : s.salio=false) (hi : interior s.base=true)
    (hu : coordenada s.base=s.producto*u0+s.resto) :
    coordenada (paso_w s b).base = (paso_w s b).producto*u0+(paso_w s b).resto := by
  simp only [paso_w, hs, Bool.false_eq_true, if_false, incremento, hi, if_true, error_paso]
  rw [hu]
  ring

theorem identidad_prefijo (bs : List Bool) (s : EstadoW) (u0 : ℝ)
    (hs : s.salio=false) (hi : prefijo_interior s.base bs)
    (hu : coordenada s.base=s.producto*u0+s.resto) :
    coordenada (recorre paso_w bs s).base =
      (recorre paso_w bs s).producto*u0+(recorre paso_w bs s).resto := by
  induction bs generalizing s with
  | nil => exact hu
  | cons b bs ih =>
    have hprim := identidad_paso s b u0 hs hi.1 hu
    cases bs with
    | nil => exact hprim
    | cons b' bs =>
      have hmarca : (paso_w s b).salio=false := by
        simp [paso_w, hs, hi.2.1]
      exact ih (paso_w s b) hmarca hi.2 hprim

theorem identidad_excursion (bs : List Bool) (c : ℤ)
    (hi : prefijo_interior (.vivo 2 c) bs) :
    coordenada (recorre paso bs (.vivo 2 c)) =
      (bs.map factor).prod*((c:ℝ)/9)+(recorre paso_w bs (inicial c)).resto := by
  have hu : coordenada (inicial c).base = (inicial c).producto*((c:ℝ)/9)+(inicial c).resto := by
    norm_num [inicial, coordenada, datos, coef]
  have h := identidad_prefijo bs (inicial c) ((c:ℝ)/9) rfl hi hu
  rw [base_recorre, producto_recorre] at h
  simpa [inicial] using h

theorem salida_controlada (bs : List Bool) (c d : ℤ) (R : ℝ)
    (hi : prefijo_interior (.vivo 2 c) bs)
    (hs : recorre paso bs (.vivo 2 c) = .vivo 1 d)
    (hprod : |(bs.map factor).prod*((c:ℝ)/9)|  ≤  1)
    (hresto : |(recorre paso_w bs (inicial c)).resto|  ≤  R) :
    |(d:ℝ)|  ≤  3*(R+1) := by
  have hident := identidad_excursion bs c hi
  have htri : |coordenada (recorre paso bs (.vivo 2 c))|  ≤  1+R := by
    rw [hident]
    exact (abs_add_le _ _).trans (add_le_add hprod hresto)
  rw [hs] at htri
  norm_num [coordenada, datos, coef, abs_div] at htri
  linarith


end RestoGao
end
end

-- Adapted from Supervivencia.lean (Said Duran).
section
/- Supervivencia de la primera excursión: se detiene la cadena al salir
   del interior. La altura k-1 es armónica y crece a lo sumo uno por paso. -/

noncomputable section

namespace SupervivenciaGao

open CadenaCompletaGao MomentosGao RestoGao

def paso_excursion (z : Estado) (b : Bool) : Estado :=
  if RestoGao.interior z then paso z b else z

def altura (z : Estado) : ℝ := match z with
  | .fusion => 0
  | .vivo k _ => ((k-1:ℕ):ℝ)

def vivo (z : Estado) : ℝ := if RestoGao.interior z then 1 else 0

theorem altura_no_negativa (z : Estado) : 0  ≤  altura z := by
  cases z <;> simp [altura]

theorem vivo_no_negativo (z : Estado) : 0  ≤  vivo z := by
  unfold vivo
  cases RestoGao.interior z <;> norm_num

theorem altura_por_vivo (z : Estado) : altura z*vivo z = altura z := by
  cases z with
  | fusion => simp [altura]
  | vivo k c =>
    cases k with
    | zero => simp [altura]
    | succ k => cases k <;> simp [altura, vivo, RestoGao.interior]

theorem altura_armonica (z : Estado) :
    (altura (paso_excursion z false)+altura (paso_excursion z true))/2 = altura z := by
  cases z with
  | fusion => simp [paso_excursion, RestoGao.interior, altura]
  | vivo k c =>
    cases k with
    | zero => simp [paso_excursion, RestoGao.interior, altura]
    | succ k =>
      cases k with
      | zero => simp [paso_excursion, RestoGao.interior, altura]
      | succ k =>
        by_cases hc : c%2=0
        · simp [paso_excursion, RestoGao.interior, paso, altura, hc]
        · simp [paso_excursion, RestoGao.interior, paso, altura, hc]
          ring

theorem altura_paso (z : Estado) (b : Bool) :
    altura (paso_excursion z b)  ≤  altura z+1 := by
  cases z with
  | fusion => simp [paso_excursion, RestoGao.interior, altura]
  | vivo k c =>
    cases k with
    | zero => simp [paso_excursion, RestoGao.interior, altura]
    | succ k =>
      cases k with
      | zero => simp [paso_excursion, RestoGao.interior, altura]
      | succ k =>
        cases b <;> by_cases hc : c%2=0 <;>
          simp [paso_excursion, RestoGao.interior, paso, altura, hc] <;> linarith

theorem altura_media (n : ℕ) (z : Estado) :
    promedio paso_excursion altura n z = altura z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [promedio, ih, altura_armonica]

theorem altura_acotada_por_vivos (n : ℕ) (z : Estado) :
    promedio paso_excursion altura n z  ≤ 
      (altura z+(n:ℝ))*promedio paso_excursion vivo n z := by
  induction n generalizing z with
  | zero => simp [promedio, altura_por_vivo]
  | succ n ih =>
    have h0 := ih (paso_excursion z false)
    have h1 := ih (paso_excursion z true)
    have p0 := promedio_no_negativo paso_excursion vivo vivo_no_negativo n (paso_excursion z false)
    have p1 := promedio_no_negativo paso_excursion vivo vivo_no_negativo n (paso_excursion z true)
    have a0 := mul_le_mul_of_nonneg_right (altura_paso z false) p0
    have a1 := mul_le_mul_of_nonneg_right (altura_paso z true) p1
    simp only [promedio, Nat.cast_add, Nat.cast_one]
    nlinarith

def supervivencia (n : ℕ) (c : ℤ) : ℝ :=
  promedio paso_excursion vivo n (.vivo 2 c)

theorem supervivencia_armonica (n : ℕ) (c : ℤ) :
    1/((n:ℝ)+1)  ≤  supervivencia n c := by
  have h := altura_acotada_por_vivos n (.vivo 2 c)
  rw [altura_media] at h
  norm_num [altura] at h
  apply (div_le_iff₀ (show (0:ℝ) < n+1 by positivity)).2
  unfold supervivencia
  nlinarith

theorem suma_vivos (l : List Estado) :
    (l.map vivo).sum = ((l.filter RestoGao.interior).length : ℝ) := by
  induction l with
  | nil => simp
  | cons z l ih => cases hb : RestoGao.interior z <;> simp [vivo, hb, ih, Nat.cast_add, add_comm]

theorem supervivencia_conteo (n : ℕ) (c : ℤ) :
    supervivencia n c =
      (((hojas paso_excursion n (.vivo 2 c)).filter RestoGao.interior).length : ℝ)/(2:ℝ)^n := by
  unfold supervivencia
  rw [promedio_hojas, suma_vivos]


end SupervivenciaGao
end
end

-- Adapted from Banda.lean (Said Duran).
section
/- Excursión detenida al alcanzar altura 0 o L. Se controla el número
   de pasos mixtos, no el tiempo físico que incluye pasos compartidos. -/

noncomputable section

namespace BandaGao

open CadenaCompletaGao MomentosGao RestoGao SupervivenciaGao

def mixto : Estado → ℕ
  | .vivo (_+2) c => if c%2=0 then 0 else 1
  | _ => 0

theorem altura_segundo_momento (z : Estado) :
    (altura (paso_excursion z false)^2+altura (paso_excursion z true)^2)/2 =
      altura z^2+(mixto z:ℝ) := by
  cases z with
  | fusion => simp [paso_excursion, RestoGao.interior, altura, mixto]
  | vivo k c =>
    cases k with
    | zero => simp [paso_excursion, RestoGao.interior, altura, mixto]
    | succ k =>
      cases k with
      | zero => simp [paso_excursion, RestoGao.interior, altura, mixto]
      | succ k =>
        by_cases hc : c%2=0
        · simp [paso_excursion, RestoGao.interior, paso, altura, mixto, hc]
        · simp [paso_excursion, RestoGao.interior, paso, altura, mixto, hc]
          ring

def paso_banda (L : ℕ) (z : Estado) (b : Bool) : Estado :=
  if altura z < (L:ℝ) then paso_excursion z b else z

def altura_banda (L : ℕ) (z : Estado) : ℝ := min (altura z) (L:ℝ)

def mixto_banda (L : ℕ) (z : Estado) : ℕ :=
  if altura z < (L:ℝ) then mixto z else 0

def energia (L : ℕ) (z : Estado) : ℝ := altura_banda L z*((L:ℝ)-altura_banda L z)

theorem altura_entera (z : Estado) : ∃ n : ℕ, altura z=(n:ℝ) := by
  cases z with
  | fusion => exact ⟨0,by simp [altura]⟩
  | vivo k c => exact ⟨k-1,rfl⟩

theorem altura_abierta (L : ℕ) (z : Estado) (hz : altura z < (L:ℝ)) :
    altura z+1  ≤  (L:ℝ) := by
  obtain ⟨n,hn⟩ := altura_entera z
  rw [hn] at hz ⊢
  have hnL : n<L := by exact_mod_cast hz
  exact_mod_cast Nat.add_one_le_iff.mpr hnL

theorem altura_banda_no_negativa (L : ℕ) (z : Estado) : 0  ≤  altura_banda L z := by
  exact le_min (altura_no_negativa z) (by positivity)

theorem energia_no_negativa (L : ℕ) (z : Estado) : 0  ≤  energia L z := by
  exact mul_nonneg (altura_banda_no_negativa L z) (sub_nonneg.mpr (min_le_right _ _))

theorem altura_banda_armonica (L : ℕ) (z : Estado) :
    (altura_banda L (paso_banda L z false)+altura_banda L (paso_banda L z true))/2 =
      altura_banda L z := by
  by_cases hz : altura z < (L:ℝ)
  · have h0 := (altura_paso z false).trans (altura_abierta L z hz)
    have h1 := (altura_paso z true).trans (altura_abierta L z hz)
    simpa [paso_banda, hz, altura_banda, min_eq_left h0, min_eq_left h1,
      min_eq_left (le_of_lt hz)] using altura_armonica z
  · simp [paso_banda, hz]

theorem energia_deriva (L : ℕ) (z : Estado) :
    (energia L (paso_banda L z false)+energia L (paso_banda L z true))/2 =
      energia L z-(mixto_banda L z:ℝ) := by
  by_cases hz : altura z < (L:ℝ)
  · have h0 := (altura_paso z false).trans (altura_abierta L z hz)
    have h1 := (altura_paso z true).trans (altura_abierta L z hz)
    have he := altura_segundo_momento z
    have hh := congrArg (fun x : ℝ => (L:ℝ)*x) (altura_armonica z)
    simp only [paso_banda, hz, if_true, energia, altura_banda, mixto_banda,
      min_eq_left h0, min_eq_left h1, min_eq_left (le_of_lt hz)]
    nlinarith
  · simp [paso_banda, mixto_banda, hz]

theorem altura_banda_media (L n : ℕ) (z : Estado) :
    promedio (paso_banda L) (altura_banda L) n z = altura_banda L z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [promedio, ih, altura_banda_armonica]

def cuenta_mixtos (L : ℕ) : ℕ → Estado → ℝ
  | 0, _ => 0
  | n+1, z => (mixto_banda L z:ℝ)+
      (cuenta_mixtos L n (paso_banda L z false)+cuenta_mixtos L n (paso_banda L z true))/2

theorem balance_energia (L n : ℕ) (z : Estado) :
    promedio (paso_banda L) (energia L) n z+cuenta_mixtos L n z = energia L z := by
  induction n generalizing z with
  | zero => simp [promedio, cuenta_mixtos]
  | succ n ih =>
    have h0 := ih (paso_banda L z false)
    have h1 := ih (paso_banda L z true)
    have hd := energia_deriva L z
    simp only [promedio, cuenta_mixtos]
    linarith

theorem cuenta_acotada (L n : ℕ) (c : ℤ) (hL : 1  ≤  L) :
    cuenta_mixtos L n (.vivo 2 c)  ≤  (L:ℝ)-1 := by
  have he := balance_energia L n (.vivo 2 c)
  have hn := promedio_no_negativo (paso_banda L) (energia L) (energia_no_negativa L) n (.vivo 2 c)
  have hLr : (1:ℝ)  ≤  L := by exact_mod_cast hL
  have hr : energia L (.vivo 2 c) = (L:ℝ)-1 := by
    norm_num [energia, altura_banda, altura, min_eq_left hLr]
  rw [hr] at he
  linarith

def toca_techo (L : ℕ) (z : Estado) : ℝ := if (L:ℝ)  ≤  altura z then 1 else 0

theorem coste_techo (L n : ℕ) (c : ℤ) (hL : 1  ≤  L) :
    promedio (paso_banda L) (toca_techo L) n (.vivo 2 c)  ≤  1/(L:ℝ) := by
  have hp : ∀ z, (L:ℝ)*toca_techo L z  ≤  altura_banda L z := by
    intro z
    by_cases hz : (L:ℝ)  ≤  altura z
    · simp [toca_techo, hz, altura_banda]
    · simpa [toca_techo, hz] using altura_banda_no_negativa L z
  have h := promedio_mono (paso_banda L) _ _ hp n (.vivo 2 c)
  rw [promedio_escalar, altura_banda_media] at h
  have hLr : (1:ℝ)  ≤  L := by exact_mod_cast hL
  have hr : altura_banda L (.vivo 2 c) = 1 := by
    norm_num [altura_banda, altura, min_eq_left hLr]
  rw [hr] at h
  apply (le_div_iff₀ (show (0:ℝ) < L by linarith)).2
  nlinarith

def paso_contador (L : ℕ) (s : Estado × ℕ) (b : Bool) : Estado × ℕ :=
  (paso_banda L s.1 b, s.2+mixto_banda L s.1)

theorem media_contador (L h : ℕ) (z : Estado) (j : ℕ) :
    promedio (paso_contador L) (fun s => (s.2:ℝ)) h (z,j) =
      (j:ℝ)+cuenta_mixtos L h z := by
  induction h generalizing z j with
  | zero => simp [promedio, cuenta_mixtos]
  | succ h ih =>
    simp only [promedio, paso_contador, ih, cuenta_mixtos, Nat.cast_add]
    ring

def supera_cuenta (n : ℕ) (s : Estado × ℕ) : ℝ := if n  ≤  s.2 then 1 else 0

theorem coste_cuenta (L h n : ℕ) (c : ℤ) (hL : 1  ≤  L) (hn : 1  ≤  n) :
    promedio (paso_contador L) (supera_cuenta n) h (.vivo 2 c,0)  ≤ 
      ((L:ℝ)-1)/(n:ℝ) := by
  have hp : ∀ s : Estado × ℕ, (n:ℝ)*supera_cuenta n s  ≤  (s.2:ℝ) := by
    intro s
    by_cases hs : n  ≤  s.2
    · simp only [supera_cuenta, hs, if_true, mul_one]
      exact_mod_cast hs
    · simp [supera_cuenta, hs]
  have hprom := promedio_mono (paso_contador L) _ _ hp h (.vivo 2 c,0)
  rw [promedio_escalar, media_contador] at hprom
  have hc := cuenta_acotada L h c hL
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  apply (le_div_iff₀ hnR).2
  norm_num at hprom
  nlinarith

theorem promedio_suma {S : Type} (p : S → Bool → S) (f g : S → ℝ)
    (h : ℕ) (s : S) : promedio p (fun z => f z+g z) h s =
      promedio p f h s+promedio p g h s := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => simp only [promedio, ih]; ring

theorem media_base (L h : ℕ) (f : Estado → ℝ) (z : Estado) (j : ℕ) :
    promedio (paso_contador L) (fun s => f s.1) h (z,j) =
      promedio (paso_banda L) f h z := by
  induction h generalizing z j with
  | zero => rfl
  | succ h ih => simp only [promedio, paso_contador, ih]

def malo_banda (L n : ℕ) (s : Estado × ℕ) : ℝ :=
  if (L:ℝ)  ≤  altura s.1 ∨ n  ≤  s.2 then 1 else 0

theorem coste_banda (L h n : ℕ) (c : ℤ) (hL : 1  ≤  L) (hn : 1  ≤  n) :
    promedio (paso_contador L) (malo_banda L n) h (.vivo 2 c,0)  ≤ 
      1/(L:ℝ)+((L:ℝ)-1)/(n:ℝ) := by
  have hp : ∀ s, malo_banda L n s  ≤  toca_techo L s.1+supera_cuenta n s := by
    intro s
    by_cases ht : (L:ℝ)  ≤  altura s.1 <;> by_cases hc : n  ≤  s.2 <;>
      simp [malo_banda, toca_techo, supera_cuenta, ht, hc]
  have hprom := promedio_mono (paso_contador L) _ _ hp h (.vivo 2 c,0)
  rw [promedio_suma, media_base] at hprom
  have h1 := coste_techo L h c hL
  have h2 := coste_cuenta L h n c hL hn
  linarith

def paso_original (s : Estado × ℕ) (b : Bool) : Estado × ℕ :=
  (paso_excursion s.1 b, s.2+mixto s.1)

def relacion (L : ℕ) (a b : Estado × ℕ) : Prop :=
  (L:ℝ)  ≤  altura b.1 ∨ a=b

theorem relacion_paso (L : ℕ) (a b : Estado × ℕ) (bit : Bool)
    (hr : relacion L a b) : relacion L (paso_original a bit) (paso_contador L b bit) := by
  rcases hr with ht | heq
  · left
    simpa [paso_contador, paso_banda, not_lt.mpr ht] using ht
  · subst a
    by_cases ht : (L:ℝ)  ≤  altura b.1
    · left
      simpa [paso_contador, paso_banda, not_lt.mpr ht] using ht
    · right
      simp [paso_original, paso_contador, paso_banda, mixto_banda, lt_of_not_ge ht]

theorem promedio_relacion {S T : Type} (p : S → Bool → S) (q : T → Bool → T)
    (R : S → T → Prop) (f : S → ℝ) (g : T → ℝ)
    (hr : ∀ a b, R a b → ∀ bit, R (p a bit) (q b bit))
    (hf : ∀ a b, R a b → f a  ≤  g b)
    (h : ℕ) (a : S) (b : T) (hab : R a b) : promedio p f h a  ≤  promedio q g h b := by
  induction h generalizing a b with
  | zero => exact hf a b hab
  | succ h ih =>
    have h0 := ih _ _ (hr a b hab false)
    have h1 := ih _ _ (hr a b hab true)
    simp only [promedio]
    linarith

theorem cola_mixtos_original (L h n : ℕ) (c : ℤ) (hL : 1  ≤  L) (hn : 1  ≤  n) :
    promedio paso_original (supera_cuenta n) h (.vivo 2 c,0)  ≤ 
      1/(L:ℝ)+((L:ℝ)-1)/(n:ℝ) := by
  have hf : ∀ a b, relacion L a b → supera_cuenta n a  ≤  malo_banda L n b := by
    intro a b hr
    rcases hr with ht | heq
    · unfold supera_cuenta malo_banda
      simp only [ht, true_or, if_true]
      split <;> norm_num
    · subst a
      by_cases ht : (L:ℝ)  ≤  altura b.1 <;> by_cases hc : n  ≤  b.2 <;>
        simp [supera_cuenta, malo_banda, ht, hc]
  have hprom := promedio_relacion paso_original (paso_contador L) (relacion L)
    (supera_cuenta n) (malo_banda L n)
    (fun a b hr bit => relacion_paso L a b bit hr) hf h
    (.vivo 2 c,0) (.vivo 2 c,0) (Or.inr rfl)
  exact hprom.trans (coste_banda L h n c hL hn)

theorem cola_mixtos_cuadrada (L h : ℕ) (c : ℤ) (hL : 1  ≤  L) :
    promedio paso_original (supera_cuenta (L^2)) h (.vivo 2 c,0)  ≤  2/(L:ℝ) := by
  have hn : 1  ≤  L^2 := by nlinarith
  have hprom := cola_mixtos_original L h (L^2) c hL hn
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0<L by omega)
  have hid : (1/(L:ℝ))*(L:ℝ)^2 = (L:ℝ) := by field_simp
  have hc : ((L:ℝ)-1)/(L:ℝ)^2  ≤  1/(L:ℝ) := by
    apply (div_le_iff₀ (show (0:ℝ) < (L:ℝ)^2 by positivity)).2
    rw [hid]
    linarith
  rw [Nat.cast_pow] at hprom
  calc
    _  ≤  1/(L:ℝ)+((L:ℝ)-1)/(L:ℝ)^2 := hprom
    _  ≤  1/(L:ℝ)+1/(L:ℝ) := by linarith
    _ = 2/(L:ℝ) := by ring


end BandaGao
end
end

-- Adapted from rachas.lean (Said Duran).
section
/-
  MANGOSTAS: reloj de una racha compartida a altura fija.
  Algebra del paso entero y conteo general del automata de valuacion
  truncada. El enlace probabilistico con bits justos se explica en
  Mangostas.md; no incluye condicionamiento a supervivencia futura.
-/

namespace Mangostas

theorem hijos_altos (p u d : Int) :
    (2*p*u)/2 = p*u /\
    (3*(2*p*u)-2*p*d)/2 = p*(3*u-d) := by
  have h : 3*(2*p*u)-2*p*d = 2*(p*(3*u-d)) := by grind
  have h0 : 2*p*u = 2*(p*u) := by grind
  rw [h, h0]
  omega

theorem paridades_altas (u d : Int) (hd : d % 2 = 1) :
    (u % 2 = 0 /\ (3*u-d) % 2 = 1) \/
    (u % 2 = 1 /\ (3*u-d) % 2 = 0) := by omega

theorem factor_par (z : Int) (h : z % 2 = 0) :
    exists w, z = 2*w := by exact ⟨z/2, by omega⟩

theorem factor_impar (z : Int) (h : z % 2 = 1) :
    exists w, z = 2*w+1 := by exact ⟨z/2, by omega⟩

theorem hijos_bajos (p u d : Int) :
    (2*p*u)/2 = p*u /\
    (3*(2*p*u)-4*p*d)/2 = p*(3*u-2*d) := by
  have h : 3*(2*p*u)-4*p*d = 2*(p*(3*u-2*d)) := by grind
  have h0 : 2*p*u = 2*(p*u) := by grind
  rw [h, h0]
  omega

theorem paridades_bajas (u d : Int) (hu : u % 2 = 1) :
    u % 2 = 1 /\ (3*u-2*d) % 2 = 1 := by omega

-- Cuenta palabras de n bits cuyo estado aun es par DESPUES de n pasos.
-- r=0: impar (racha terminada); r=A: divisible por 2^A, incluido c=0.
def vivos (A r : Nat) : Nat -> Nat
  | 0 => if r = 0 then 0 else 1
  | n+1 => if r = 0 then 0 else
      if r < A then 2*vivos A (r-1) n
      else vivos A A n + vivos A (A-1) n

theorem conteo_bajo (A n r : Nat) (hr : r < A) :
    vivos A r n = if n < r then 2^n else 0 := by
  induction n generalizing r with
  | zero =>
    by_cases h : r = 0
    · simp [vivos, h]
    · have hp : 0 < r := by omega
      simp [vivos, h, hp]
  | succ n ih =>
    by_cases hz : r = 0
    · simp [vivos, hz]
    · rw [vivos, if_neg hz, if_pos hr, ih (r-1) (by omega)]
      by_cases hn : n+1 < r
      · have hnr : n < r-1 := by omega
        simp [hn, hnr, Nat.pow_succ, Nat.mul_comm]
      · have hnr : ¬ n < r-1 := by omega
        simp [hn, hnr]

theorem conteo_alto (A n : Nat) (ha : 0 < A) :
    vivos A A n = if n < A then 2^n else 2^(A-1) := by
  induction n with
  | zero => simp [vivos, Nat.ne_of_gt ha, ha]
  | succ n ih =>
    rw [vivos, if_neg (by omega : A  ≠  0), if_neg (by omega : ¬ A < A)]
    rw [ih, conteo_bajo A n (A-1) (by omega)]
    by_cases h : n+1 < A
    · have h1 : n < A := by omega
      have h2 : n < A-1 := by omega
      simp [h, h1, h2, Nat.pow_succ]
      omega
    · by_cases h1 : n < A
      · have he : n = A-1 := by omega
        have h2 : ¬ n < A-1 := by omega
        rw [if_pos h1, if_neg h2, if_neg h]
        simp [he]
      · have h2 : ¬ n < A-1 := by omega
        simp [h, h1, h2]

-- Adv: tras (2,1398101), bit 0 entra en (3,2^21).
-- Un bit compartido 1 YA produce c impar: no hay 21 pasos forzados.
theorem adversarial_entrada :
    (3*(1398101 : Int)+1)/2 = 2097152 := by decide

theorem adversarial_salida_rapida :
    ((3*(2097152 : Int)+1-3^3)/2) % 2 = 1 := by decide

theorem adversarial_cuenta : vivos 1 1 20 = 1 := by decide


end Mangostas
end

-- Adapted from RachasEnteras.lean (Said Duran).
section
/- Conteo de palabras que realizan n pasos compartidos consecutivos.
   Es P(L>=n), no P(L>n): la paridad se comprueba antes de cada paso. -/

noncomputable section

namespace RachasEnterasGao

open CadenaCompletaGao MomentosGao

def cuenta (D : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 1
  | n+1, c => if c%2=0 then cuenta D n (c/2)+cuenta D n ((3*c-D)/2) else 0

theorem cuenta_baja (r n : ℕ) (d u : ℤ) (hu : u%2=1) :
    cuenta ((2:ℤ)^(r+1)*d) n ((2:ℤ)^r*u) = if n  ≤  r then 2^n else 0 := by
  induction r generalizing n d u with
  | zero => cases n <;> simp [cuenta, hu]
  | succ r ih =>
    have hcin : (2:ℤ)^(r+1)*u = 2*(2:ℤ)^r*u := by rw [pow_succ]; ring
    have hd : (2:ℤ)^(r+1+1)*d = 4*(2:ℤ)^r*d := by simp only [pow_succ]; ring
    have hc : ((2:ℤ)^(r+1)*u)%2=0 := by
      rw [show (2:ℤ)^(r+1)*u = 2*((2:ℤ)^r*u) by rw [pow_succ]; ring]
      omega
    cases n with
    | zero => simp [cuenta]
    | succ n =>
      rw [cuenta, if_pos hc, hcin, hd]
      rw [(Mangostas.hijos_bajos ((2:ℤ)^r) u d).1,
        (Mangostas.hijos_bajos ((2:ℤ)^r) u d).2]
      rw [show 4*(2:ℤ)^r*d = (2:ℤ)^(r+1)*(2*d) by rw [pow_succ]; ring]
      rw [ih n (2*d) u hu, ih n (2*d) (3*u-2*d) (by omega)]
      by_cases hn : n  ≤  r
      · have hs : n+1  ≤  r+1 := by omega
        simp [hn, hs, pow_succ]
        omega
      · have hs : ¬n+1  ≤  r+1 := by omega
        simp [hn, hs]

theorem cuenta_alta (r n : ℕ) (d u : ℤ) (hd : d%2=1) :
    cuenta ((2:ℤ)^(r+1)*d) n ((2:ℤ)^(r+1)*u) =
      if n  ≤  r+1 then 2^n else 2^(r+1) := by
  induction n generalizing u with
  | zero => simp [cuenta]
  | succ n ih =>
    have hcin : (2:ℤ)^(r+1)*u = 2*(2:ℤ)^r*u := by rw [pow_succ]; ring
    have hdin : (2:ℤ)^(r+1)*d = 2*(2:ℤ)^r*d := by rw [pow_succ]; ring
    have hc : ((2:ℤ)^(r+1)*u)%2=0 := by
      rw [show (2:ℤ)^(r+1)*u = 2*((2:ℤ)^r*u) by rw [pow_succ]; ring]
      omega
    have hrec : cuenta ((2:ℤ)^(r+1)*d) (n+1) ((2:ℤ)^(r+1)*u) =
        (if n  ≤  r+1 then 2^n else 2^(r+1))+(if n  ≤  r then 2^n else 0) := by
      rw [cuenta, if_pos hc, hcin, hdin]
      rw [(Mangostas.hijos_altos ((2:ℤ)^r) u d).1,
        (Mangostas.hijos_altos ((2:ℤ)^r) u d).2]
      rw [← hdin]
      by_cases hu : u%2=0
      · have he : u=2*(u/2) := by omega
        have hf : (2:ℤ)^r*u = (2:ℤ)^(r+1)*(u/2) := by
          calc
            _ = (2:ℤ)^r*(2*(u/2)) := congrArg (fun x => (2:ℤ)^r*x) he
            _ = _ := by rw [pow_succ]; ring
        rw [hf, ih (u/2), cuenta_baja r n d (3*u-d) (by omega)]
      · have hv : (3*u-d)%2=0 := by omega
        have he : 3*u-d=2*((3*u-d)/2) := by omega
        have hf : (2:ℤ)^r*(3*u-d) = (2:ℤ)^(r+1)*((3*u-d)/2) := by
          calc
            _ = (2:ℤ)^r*(2*((3*u-d)/2)) := congrArg (fun x => (2:ℤ)^r*x) he
            _ = _ := by rw [pow_succ]; ring
        rw [hf, ih ((3*u-d)/2), cuenta_baja r n d u (by omega)]
        omega
    rw [hrec]
    by_cases hn : n  ≤  r
    · have ha : n  ≤  r+1 := by omega
      have hb : n+1  ≤  r+1 := by omega
      simp [hn, ha, hb, pow_succ]
      omega
    · have hb : ¬n+1  ≤  r+1 := by omega
      by_cases ha : n  ≤  r+1
      · have he : n=r+1 := by omega
        simp [he]
      · simp [hn, ha, hb]

theorem clasificacion (A : ℕ) (c : ℤ) :
    (∃ u, c=(2:ℤ)^A*u) ∨
      ∃ r, r<A ∧ ∃ u, u%2=1 ∧ c=(2:ℤ)^r*u := by
  induction A generalizing c with
  | zero => exact Or.inl ⟨c,by simp⟩
  | succ A ih =>
    by_cases hc : c%2=0
    · have he : c=2*(c/2) := by omega
      rcases ih (c/2) with ⟨u,hu⟩ | ⟨r,hr,u,hu,hf⟩
      · left
        refine ⟨u,?_⟩
        calc
          c = 2*((2:ℤ)^A*u) := by rw [← hu]; exact he
          _ = (2:ℤ)^(A+1)*u := by rw [pow_succ]; ring
      · right
        refine ⟨r+1,by omega,u,hu,?_⟩
        calc
          c = 2*((2:ℤ)^r*u) := by rw [← hf]; exact he
          _ = (2:ℤ)^(r+1)*u := by rw [pow_succ]; ring
    · right
      exact ⟨0,by omega,c,by omega,by simp⟩

theorem cuenta_uniforme (A s : ℕ) (d c : ℤ) (hA : 1  ≤  A) (hd : d%2=1) :
    cuenta ((2:ℤ)^A*d) (A+s) c  ≤  2^A := by
  rcases clasificacion A c with ⟨u,hc⟩ | ⟨r,hr,u,hu,hc⟩
  · rw [hc]
    cases A with
    | zero => omega
    | succ r =>
      rw [cuenta_alta r (r+1+s) d u hd]
      by_cases hs : s=0
      · subst s
        simp
      · simp [show ¬r+1+s  ≤  r+1 by omega]
  · have ha : r+1+(A-(r+1))=A := by omega
    have hf : (2:ℤ)^A*d = (2:ℤ)^(r+1)*((2:ℤ)^(A-(r+1))*d) := by
      rw [← mul_assoc, ← pow_add, ha]
    rw [hc, hf, cuenta_baja r (A+s) ((2:ℤ)^(A-(r+1))*d) u hu]
    simp [show ¬ A+s  ≤  r by omega]

def probabilidad (D : ℤ) (n : ℕ) (c : ℤ) : ℝ := (cuenta D n c:ℝ)/(2:ℝ)^n

theorem probabilidad_sucesor (D : ℤ) (n : ℕ) (c : ℤ) :
    probabilidad D (n+1) c = if c%2=0 then
      (probabilidad D n (c/2)+probabilidad D n ((3*c-D)/2))/2 else 0 := by
  by_cases hc : c%2=0
  · simp [probabilidad, cuenta, hc, pow_succ]
    ring
  · simp [probabilidad, cuenta, hc]

theorem cola_uniforme (A s : ℕ) (d c : ℤ) (hA : 1  ≤  A) (hd : d%2=1) :
    probabilidad ((2:ℤ)^A*d) (A+s) c  ≤  1/(2:ℝ)^s := by
  have hc : (cuenta ((2:ℤ)^A*d) (A+s) c:ℝ)  ≤  (2:ℝ)^A := by
    exact_mod_cast cuenta_uniforme A s d c hA hd
  calc
    _  ≤  (2:ℝ)^A/(2:ℝ)^(A+s) := div_le_div_of_nonneg_right hc (by positivity)
    _ = 1/(2:ℝ)^s := by rw [pow_add]; field_simp

def racha_cadena : ℕ → Estado → ℝ
  | 0, _ => 1
  | n+1, .vivo (k+2) c => if c%2=0 then
      (racha_cadena n (paso (.vivo (k+2) c) false)+
        racha_cadena n (paso (.vivo (k+2) c) true))/2 else 0
  | _+1, _ => 0

theorem racha_original (k n : ℕ) (c : ℤ) :
    racha_cadena n (.vivo (k+2) c) = probabilidad (coef (k+2)-1) n c := by
  induction n generalizing c with
  | zero => simp [racha_cadena, probabilidad, cuenta]
  | succ n ih =>
    rw [probabilidad_sucesor]
    by_cases hc : c%2=0
    · simp only [racha_cadena, hc, if_true, paso, Bool.false_eq_true, if_false, ih]
      have he : (3*c+1-coef (k+2))/2 = (3*c-(coef (k+2)-1))/2 := by
        congr 1
        omega
      rw [he]
    · simp [racha_cadena, hc]

theorem cola_racha_original (k A s : ℕ) (c d : ℤ) (hA : 1  ≤  A)
    (hd : d%2=1) (hD : coef (k+2)-1=(2:ℤ)^A*d) :
    racha_cadena (A+s) (.vivo (k+2) c)  ≤  1/(2:ℝ)^s := by
  rw [racha_original, hD]
  exact cola_uniforme A s d c hA hd


end RachasEnterasGao
end
end

-- Adapted from UmbralRachas.lean (Said Duran).
section
/- Umbral diádico de una racha: v2(3^k-1)<=2+floor(log2 k).
   La multiplicidad se aplica a un natural no nulo; c sigue siendo firmado. -/

noncomputable section

namespace UmbralRachasGao

open CadenaCompletaGao RachasEnterasGao

def orden (k : ℕ) : ℕ := padicValNat 2 (3^k-1)

theorem diferencia_positiva (k : ℕ) (hk : 1  ≤  k) : 1  ≤  3^k-1 := by
  cases k with
  | zero => omega
  | succ k =>
    have hp : 0 < (3:ℕ)^k := pow_pos (by decide) k
    rw [pow_succ]
    omega

theorem orden_positivo (k : ℕ) (hk : 1  ≤  k) : 1  ≤  orden k := by
  have hn : 3^k-1  ≠  0 := by have h := diferencia_positiva k hk; omega
  have hp : (3:ℕ)^k%2=1 := by norm_num [Nat.pow_mod]
  have hd : 2 ∣ 3^k-1 := Nat.dvd_of_mod_eq_zero (by omega)
  exact one_le_padicValNat_of_dvd hn hd

theorem orden_par (k : ℕ) (hk : 1  ≤  k) (he : Even k) :
    orden k = 2+padicValNat 2 k := by
  have h := padicValNat.pow_two_sub_one (x:=3) (n:=k)
    (by decide) (by decide) (by omega) he
  have h4 : padicValNat 2 4=2 := by
    change padicValNat 2 (2^2)=2
    exact padicValNat.prime_pow 2
  have h2 : padicValNat 2 2=1 := by
    change padicValNat 2 (2^1)=1
    exact padicValNat.prime_pow 1
  norm_num only at h
  rw [h4, h2] at h
  unfold orden
  omega

theorem orden_impar (k : ℕ) (hk : 1  ≤  k) (ho : Odd k) : orden k=1 := by
  have hn : 3^k-1  ≠  0 := by have h := diferencia_positiva k hk; omega
  have hm : (3:ℕ)^k%4=3 := by
    obtain ⟨j,hj⟩ := ho.exists_bit1
    rw [hj, pow_add, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  have hN : (3^k-1)%4=2 := by omega
  have ha := orden_positivo k hk
  have hb : orden k < 2 := by
    by_contra hb
    have hdiv : 2^2 ∣ 3^k-1 := (padicValNat_dvd_iff_le hn).2 (show 2  ≤  orden k by omega)
    have hz := Nat.mod_eq_zero_of_dvd hdiv
    norm_num at hz
    omega
  omega

theorem orden_cota (k : ℕ) (hk : 1  ≤  k) : orden k  ≤  2+Nat.log 2 k := by
  rcases Nat.even_or_odd k with he | ho
  · rw [orden_par k hk he]
    have h := padicValNat_le_nat_log (p:=2) k
    omega
  · rw [orden_impar k hk ho]
    omega

theorem factor_impar (k : ℕ) (hk : 1  ≤  k) :
    ∃ d : ℤ, d%2=1 ∧ coef k-1=(2:ℤ)^(orden k)*d := by
  have hpos := diferencia_positiva k hk
  have hn : 3^k-1  ≠  0 := by omega
  have hdiv : 2^(orden k) ∣ 3^k-1 := (padicValNat_dvd_iff_le hn).2 le_rfl
  obtain ⟨d,hd⟩ := hdiv
  have hnd : ¬2 ∣ d := by
    rintro ⟨e,he⟩
    apply pow_succ_padicValNat_not_dvd (p:=2) hn
    refine ⟨e,?_⟩
    change 3^k-1 = 2^(orden k+1)*e
    rw [hd, he, pow_succ]
    ring
  have hodd : d%2=1 := by
    have hm : d%2  ≠  0 := by intro h; exact hnd (Nat.dvd_of_mod_eq_zero h)
    omega
  refine ⟨(d:ℤ),by exact_mod_cast hodd,?_⟩
  rw [coef_es_potencia]
  have he := congrArg (fun n : ℕ => (n:ℤ)) hd
  have hge : 1  ≤  3^k := by omega
  simpa only [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] using he

theorem cola_con_orden (k s : ℕ) (c : ℤ) :
    racha_cadena (orden (k+2)+s) (.vivo (k+2) c)  ≤  1/(2:ℝ)^s := by
  obtain ⟨d,hd,hD⟩ := factor_impar (k+2) (by omega)
  exact cola_racha_original k (orden (k+2)) s c d (orden_positivo _ (by omega)) hd hD

theorem cola_umbral (k a s : ℕ) (c : ℤ) (ha : orden (k+2)  ≤  a) :
    racha_cadena (a+s) (.vivo (k+2) c)  ≤  1/(2:ℝ)^s := by
  obtain ⟨d,hd,hD⟩ := factor_impar (k+2) (by omega)
  have he : orden (k+2)+(a-orden (k+2)+s)=a+s := by omega
  have hc := cuenta_uniforme (orden (k+2)) (a-orden (k+2)+s) d c
    (orden_positivo _ (by omega)) hd
  rw [he] at hc
  have hp : (2:ℕ)^(orden (k+2))  ≤  2^a := Nat.pow_le_pow_right (by decide) ha
  have hR : (cuenta ((2:ℤ)^(orden (k+2))*d) (a+s) c:ℝ)  ≤  (2:ℝ)^a := by
    exact_mod_cast hc.trans hp
  rw [racha_original, hD, probabilidad]
  calc
    _  ≤  (2:ℝ)^a/(2:ℝ)^(a+s) := div_le_div_of_nonneg_right hR (by positivity)
    _ = 1/(2:ℝ)^s := by rw [pow_add]; field_simp


end UmbralRachasGao
end
end

-- Adapted from Reloj.lean (Said Duran).
section
/- Reloj físico por bloques deterministas de bits justos. El contador
   registra los pasos mixtos, incluido el de salida de la excursión. -/

noncomputable section

namespace RelojGao

open CadenaCompletaGao MomentosGao SupervivenciaGao BandaGao
open RachasEnterasGao UmbralRachasGao

theorem altura_por_mixtos (z : Estado) (b : Bool) :
    altura (paso_excursion z b)  ≤  altura z+(mixto z:ℝ) := by
  cases z with
  | fusion => simp [paso_excursion, RestoGao.interior, altura, mixto]
  | vivo k c =>
    cases k with
    | zero => simp [paso_excursion, RestoGao.interior, altura, mixto]
    | succ k =>
      cases k with
      | zero => simp [paso_excursion, RestoGao.interior, altura, mixto]
      | succ k =>
        cases b <;> by_cases hc : c%2=0 <;>
          simp [paso_excursion, RestoGao.interior, paso, altura, mixto, hc] <;> linarith

def EstadoReloj := {z : Estado × ℕ // altura z.1  ≤  (z.2:ℝ)+1}

def paso_reloj (z : EstadoReloj) (b : Bool) : EstadoReloj :=
  ⟨paso_original z.val b, by
    have h := altura_por_mixtos z.val.1 b
    have hz := z.property
    simp only [paso_original, Nat.cast_add]
    linarith⟩

def inicial (c : ℤ) : EstadoReloj := ⟨(.vivo 2 c,0), by norm_num [altura]⟩

def retraso (j : ℕ) (z : Estado × ℕ) : ℝ :=
  if RestoGao.interior z.1 = true ∧ z.2 < j then 1 else 0

theorem retraso_cota (j : ℕ) (z : Estado × ℕ) : retraso j z  ≤  1 := by
  unfold retraso
  split <;> norm_num

theorem promedio_imposible (h j : ℕ) (z : Estado × ℕ) (hj : j  ≤  z.2) :
    promedio paso_original (retraso j) h z = 0 := by
  induction h generalizing z with
  | zero => simp [promedio, retraso, show ¬z.2<j by omega]
  | succ h ih =>
    have h0 := ih (paso_original z false) (by simp only [paso_original]; omega)
    have h1 := ih (paso_original z true) (by simp only [paso_original]; omega)
    simp [promedio, h0, h1]

theorem paso_fuera (z : Estado × ℕ) (b : Bool) (hz : RestoGao.interior z.1 = false) :
    paso_original z b = z := by
  rcases z with ⟨z,j⟩
  cases z with
  | fusion => simp [paso_original, paso_excursion, mixto, RestoGao.interior]
  | vivo k c =>
    cases k with
    | zero => simp [paso_original, paso_excursion, mixto, RestoGao.interior]
    | succ k => cases k <;> simp_all [paso_original, paso_excursion, mixto, RestoGao.interior]

theorem promedio_fuera (h j : ℕ) (z : Estado × ℕ)
    (hz : RestoGao.interior z.1 = false) : promedio paso_original (retraso j) h z = 0 := by
  induction h with
  | zero => simp [promedio, retraso, hz]
  | succ h ih => simp [promedio, paso_fuera z false hz, paso_fuera z true hz, ih]

theorem media_reloj (h : ℕ) (f : Estado × ℕ → ℝ) (z : EstadoReloj) :
    promedio paso_reloj (fun w => f w.val) h z = promedio paso_original f h z.val := by
  induction h generalizing z with
  | zero => rfl
  | succ h ih => simp only [promedio]; rw [ih (paso_reloj z false), ih (paso_reloj z true)]; rfl

theorem sin_progreso (h : ℕ) (z : Estado × ℕ) :
    promedio paso_original (retraso (z.2+1)) h z  ≤  racha_cadena h z.1 := by
  induction h generalizing z with
  | zero => exact retraso_cota _ _
  | succ h ih =>
    rcases z with ⟨z,j⟩
    cases z with
    | fusion => rw [promedio_fuera (h+1) (j+1) (.fusion,j) (by rfl)]; rfl
    | vivo k c =>
      cases k with
      | zero => rw [promedio_fuera (h+1) (j+1) (.vivo 0 c,j) (by rfl)]; rfl
      | succ k =>
        cases k with
        | zero => rw [promedio_fuera (h+1) (j+1) (.vivo 1 c,j) (by rfl)]; rfl
        | succ k =>
          by_cases hc : c%2=0
          · have h0 := ih (paso_original (.vivo (k+2) c,j) false)
            have h1 := ih (paso_original (.vivo (k+2) c,j) true)
            simp only [paso_original, paso_excursion, RestoGao.interior, if_true,
              mixto, hc, Nat.add_zero] at h0 h1
            simpa only [promedio, racha_cadena, hc, if_true, paso_original,
              paso_excursion, RestoGao.interior, mixto, Nat.add_zero] using
              div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num : (0:ℝ)  ≤  2)
          · have h0 := promedio_imposible h (j+1)
              (paso_original (.vivo (k+2) c,j) false)
              (by simp [paso_original, mixto, hc])
            have h1 := promedio_imposible h (j+1)
              (paso_original (.vivo (k+2) c,j) true)
              (by simp [paso_original, mixto, hc])
            simp only [promedio, h0, h1, racha_cadena, hc, if_false]
            norm_num

theorem promedio_componer {S : Type} (p : S → Bool → S) (f : S → ℝ)
    (m n : ℕ) (z : S) : promedio p f (m+n) z =
      promedio p (fun w => promedio p f n w) m z := by
  induction m generalizing z with
  | zero => simp [promedio]
  | succ m ih => simp only [Nat.succ_add, promedio, ih]

theorem bloque (n j a s : ℕ) (z : EstadoReloj) (hj : j < n)
    (ha : 2+Nat.log 2 (n+2)  ≤  a) :
    promedio paso_reloj (fun w => retraso (j+1) w.val) (a+s+1) z  ≤ 
      retraso j z.val+1/(2:ℝ)^s := by
  rw [media_reloj]
  have hp : 0  ≤  1/(2:ℝ)^s := by positivity
  by_cases hz : RestoGao.interior z.val.1 = true
  · by_cases hc : z.val.2 < j
    · have hle := promedio_mono paso_original (retraso (j+1)) (fun _ => 1)
        (retraso_cota (j+1)) (a+s+1) z.val
      rw [promedio_constante] at hle
      simp only [retraso, hz, hc, and_self, if_true]
      linarith
    · by_cases he : z.val.2=j
      · have hn := sin_progreso (a+s+1) z.val
        rw [he] at hn
        have hr : racha_cadena (a+s+1) z.val.1  ≤  1/(2:ℝ)^s := by
          have hi := z.property
          cases hbase : z.val.1 with
          | fusion => simp [hbase, RestoGao.interior] at hz
          | vivo k c =>
            cases k with
            | zero => simp [hbase, RestoGao.interior] at hz
            | succ k =>
              cases k with
              | zero => simp [hbase, RestoGao.interior] at hz
              | succ k =>
                rw [hbase, he] at hi
                simp only [altura, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hi
                have hk : k  ≤  j := by exact_mod_cast (show (k:ℝ)  ≤  (j:ℝ) by linarith)
                have hlog : Nat.log 2 (k+2)  ≤  Nat.log 2 (n+2) := Nat.log_mono_right (by omega)
                have ho := orden_cota (k+2) (by omega)
                have hu := cola_umbral k (a+1) s c (by omega)
                simpa only [hbase, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu
        simp only [retraso, hz, hc, and_false, if_false, zero_add]
        exact hn.trans hr
      · have hge : j+1  ≤  z.val.2 := by omega
        rw [promedio_imposible _ _ _ hge]
        simp [retraso, hc]
  · have hf : RestoGao.interior z.val.1 = false := by
      cases heq : RestoGao.interior z.val.1 <;> simp_all
    rw [promedio_fuera _ _ _ hf]
    simp [retraso, hf]

theorem reloj_bloques (n j a s : ℕ) (z : EstadoReloj) (hj : j  ≤  n)
    (ha : 2+Nat.log 2 (n+2)  ≤  a) :
    promedio paso_reloj (fun w => retraso j w.val) (j*(a+s+1)) z  ≤ 
      (j:ℝ)/(2:ℝ)^s := by
  induction j with
  | zero => simp [promedio, retraso]
  | succ j ih =>
    have hi := ih (by omega)
    have hb := promedio_mono paso_reloj
      (fun w => promedio paso_reloj (fun v => retraso (j+1) v.val) (a+s+1) w)
      (fun w => retraso j w.val+1/(2:ℝ)^s)
      (fun w => bloque n j a s w (by omega) ha) (j*(a+s+1)) z
    rw [promedio_suma, promedio_constante] at hb
    rw [Nat.succ_mul, promedio_componer]
    simp only [Nat.cast_add, Nat.cast_one]
    calc
      _  ≤  promedio paso_reloj (fun w => retraso j w.val) (j*(a+s+1)) z+1/(2:ℝ)^s := hb
      _  ≤  (j:ℝ)/(2:ℝ)^s+1/(2:ℝ)^s := by linarith
      _ = ((j:ℝ)+1)/(2:ℝ)^s := by ring

/- M6: probabilidad de seguir vivo con menos de n mixtos en el horizonte.
   Equivale a que min(tau, tiempo del n-ésimo mixto) sea mayor que H. -/
theorem reloj_original (n a s : ℕ) (c : ℤ)
    (ha : 2+Nat.log 2 (n+2)  ≤  a) :
    promedio paso_original (retraso n) (n*(a+s+1)) (.vivo 2 c,0)  ≤ 
      (n:ℝ)/(2:ℝ)^s := by
  have h := reloj_bloques n n a s (inicial c) le_rfl ha
  rw [media_reloj] at h
  exact h

theorem media_excursion (h : ℕ) (f : Estado → ℝ) (z : Estado) (j : ℕ) :
    promedio paso_original (fun w => f w.1) h (z,j) = promedio paso_excursion f h z := by
  induction h generalizing z j with
  | zero => rfl
  | succ h ih => simp only [promedio, paso_original, ih]

/- H3: cola del tiempo físico de la primera excursión; c es cualquier entero. -/
theorem cola_excursion (L n a s : ℕ) (c : ℤ) (hL : 1  ≤  L) (hn : 1  ≤  n)
    (ha : 2+Nat.log 2 (n+2)  ≤  a) :
    supervivencia (n*(a+s+1)) c  ≤ 
      1/(L:ℝ)+((L:ℝ)-1)/(n:ℝ)+(n:ℝ)/(2:ℝ)^s := by
  have hp : ∀ z : Estado × ℕ, vivo z.1  ≤  retraso n z+supera_cuenta n z := by
    intro z
    by_cases hi : RestoGao.interior z.1=true <;> by_cases hj : n  ≤  z.2 <;>
      simp [vivo, retraso, supera_cuenta, hi, hj, show z.2<n ↔ ¬n ≤ z.2 by omega]
  have hprom := promedio_mono paso_original _ _ hp (n*(a+s+1)) (.vivo 2 c,0)
  rw [promedio_suma, media_excursion] at hprom
  have hr := reloj_original n a s c ha
  have hm := cola_mixtos_original L (n*(a+s+1)) n c hL hn
  unfold supervivencia
  linarith


end RelojGao
end
end

-- Adapted from Producto.lean (Said Duran).
section
/- Producto normalizado Q_t=Pi_t/(31/32)^t. La raíz de |Q_t| es
   superarmónica para el árbol de bits. Cota finita desde un tiempo T. -/

noncomputable section

namespace ProductoGao

open MomentosGao RestoGao

def rho : ℝ := 31/32
def razon : ℝ := 61/62
def paso_producto (x : ℝ) (b : Bool) : ℝ := factor b/rho*x
def potencial (x : ℝ) : ℝ := Real.sqrt |x|

theorem deriva_producto (x : ℝ) :
    (potencial (paso_producto x false)+potencial (paso_producto x true))/2  ≤ 
      razon*potencial x := by
  have h0 : Real.sqrt ((1/2:ℝ)/rho)  ≤  23/32 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    norm_num [rho]
  have h1 : Real.sqrt ((3/2:ℝ)/rho)  ≤  319/256 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    norm_num [rho]
  have hx := Real.sqrt_nonneg |x|
  have ha := mul_le_mul_of_nonneg_right h0 hx
  have hb := mul_le_mul_of_nonneg_right h1 hx
  have he0 : potencial (paso_producto x false) = Real.sqrt ((1/2:ℝ)/rho)*potencial x := by
    unfold potencial paso_producto
    rw [abs_mul, abs_of_nonneg (by norm_num [factor, rho])]
    rw [Real.sqrt_mul (by norm_num [factor, rho])]
    rfl
  have he1 : potencial (paso_producto x true) = Real.sqrt ((3/2:ℝ)/rho)*potencial x := by
    unfold potencial paso_producto
    rw [abs_mul, abs_of_nonneg (by norm_num [factor, rho])]
    rw [Real.sqrt_mul (by norm_num [factor, rho])]
    rfl
  rw [he0, he1]
  unfold razon potencial
  linarith

theorem momento_producto (n : ℕ) (x : ℝ) :
    promedio paso_producto potencial n x  ≤  razon^n*potencial x := by
  induction n generalizing x with
  | zero => simp [promedio]
  | succ n ih =>
    have h0 := ih (paso_producto x false)
    have h1 := ih (paso_producto x true)
    have hp : 0  ≤  razon^n := pow_nonneg (by norm_num [razon]) n
    have hd := mul_le_mul_of_nonneg_left (deriva_producto x) hp
    simp only [promedio, pow_succ]
    nlinarith

theorem maximo_producto (n : ℕ) (x : ℝ) :
    MaximosGao.cruce paso_producto abs 1 n x  ≤  potencial x := by
  apply MaximosGao.cruce_dominado
  · intro z
    unfold MaximosGao.indicador
    split
    · rename_i hz
      have h := Real.sqrt_le_sqrt (le_of_lt hz)
      simpa [potencial] using h
    · exact Real.sqrt_nonneg |z|
  · intro z
    have h := deriva_producto z
    have hz := Real.sqrt_nonneg |z|
    unfold razon at h
    unfold potencial at h ⊢
    linarith

/- Probabilidad de un cruce en los instantes T,...,T+H:
   primero se promedian T bits y luego H bits adicionales. -/
def cruce_desde (T H : ℕ) : ℝ :=
  promedio paso_producto (MaximosGao.cruce paso_producto abs 1 H) T 1

theorem producto_desde (T H : ℕ) : cruce_desde T H  ≤  razon^T := by
  have hc := promedio_mono paso_producto _ potencial (maximo_producto H) T 1
  have hm := momento_producto T 1
  norm_num [potencial] at hm
  exact hc.trans hm

theorem producto_palabra (bs : List Bool) (x : ℝ) :
    recorre paso_producto bs x = (bs.map factor).prod / rho^bs.length*x := by
  induction bs generalizing x with
  | nil => simp [recorre]
  | cons b bs ih =>
    simp only [recorre, ih, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ, paso_producto]
    field_simp


end ProductoGao
end
end

-- Adapted from Palabras.lean (Said Duran).
section
/- Un único espacio finito de palabras para combinar eventos dependientes. -/

noncomputable section
open Classical

namespace PalabrasGao

open MomentosGao RestoGao

def media : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (media n (fun bs => f (false::bs))+media n (fun bs => f (true::bs)))/2

def marca (P : Prop) : ℝ := if P then 1 else 0

theorem media_constante (n : ℕ) (x : ℝ) : media n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [media, ih]

theorem media_mono (n : ℕ) (f g : List Bool → ℝ)
    (h : ∀ bs, bs.length=n → f bs  ≤  g bs) : media n f  ≤  media n g := by
  induction n generalizing f g with
  | zero => simpa [media] using h [] rfl
  | succ n ih =>
    have h0 := ih (fun bs => f (false::bs)) (fun bs => g (false::bs))
      (fun bs hb => h (false::bs) (by simp [hb]))
    have h1 := ih (fun bs => f (true::bs)) (fun bs => g (true::bs))
      (fun bs hb => h (true::bs) (by simp [hb]))
    simp only [media]
    linarith

theorem media_congr (n : ℕ) (f g : List Bool → ℝ)
    (h : ∀ bs, bs.length=n → f bs = g bs) : media n f = media n g := by
  apply le_antisymm
  · exact media_mono n f g (fun bs hb => le_of_eq (h bs hb))
  · exact media_mono n g f (fun bs hb => le_of_eq (h bs hb).symm)

theorem media_suma (n : ℕ) (f g : List Bool → ℝ) :
    media n (fun bs => f bs+g bs) = media n f+media n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [media, ih]; ring

theorem media_recorre {S : Type} (p : S → Bool → S) (f : S → ℝ) (n : ℕ) (z : S) :
    media n (fun bs => f (recorre p bs z)) = promedio p f n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [media, recorre, ih, promedio]

theorem media_append (m n : ℕ) (f : List Bool → ℝ) :
    media (m+n) f = media m (fun pre => media n (fun post => f (pre++post))) := by
  induction m generalizing f with
  | zero => simp [media]
  | succ m ih => simp only [Nat.succ_add, media, ih, List.cons_append]

theorem media_take (m n : ℕ) (f : List Bool → ℝ) :
    media (m+n) (fun bs => f (bs.take m)) = media m f := by
  induction m generalizing f with
  | zero => simp [media, media_constante]
  | succ m ih =>
    simp only [Nat.succ_add, media, List.take_succ_cons]
    rw [ih (fun bs => f (false::bs)), ih (fun bs => f (true::bs))]

def cruza {S : Type} (p : S → Bool → S) (u : S → ℝ) (U : ℝ) : List Bool → S → Prop
  | [], z => U < u z
  | b::bs, z => U < u z ∨ cruza p u U bs (p z b)

theorem media_cruza {S : Type} (p : S → Bool → S) (u : S → ℝ) (U : ℝ)
    (n : ℕ) (z : S) :
    media n (fun bs => marca (cruza p u U bs z)) = MaximosGao.cruce p u U n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    by_cases hz : U < u z
    · simp [media, cruza, hz, marca, media_constante, MaximosGao.cruce]
    · simp only [media, cruza, hz, false_or, ih, MaximosGao.cruce, if_false]

theorem cruza_prefijo {S : Type} (p : S → Bool → S) (u : S → ℝ) (U : ℝ)
    (pre post : List Bool) (z : S) (h : ¬cruza p u U (pre++post) z) :
    u (recorre p pre z)  ≤  U := by
  induction pre generalizing z with
  | nil =>
    cases post <;> simp only [List.nil_append, cruza, not_or] at h
    · exact le_of_not_gt h
    · exact le_of_not_gt h.1
  | cons b pre ih =>
    simp only [List.cons_append, cruza, not_or] at h
    exact ih (p z b) h.2

theorem recorre_append {S : Type} (p : S → Bool → S) (pre post : List Bool) (z : S) :
    recorre p (pre++post) z = recorre p post (recorre p pre z) := by
  induction pre generalizing z with
  | nil => rfl
  | cons b pre ih => exact ih (p z b)

def cruce_producto (T : ℕ) (bs : List Bool) : Prop :=
  cruza ProductoGao.paso_producto abs 1 (bs.drop T)
    (recorre ProductoGao.paso_producto (bs.take T) 1)

theorem media_producto (T D : ℕ) :
    media (T+D) (fun bs => marca (cruce_producto T bs)) = ProductoGao.cruce_desde T D := by
  rw [media_append]
  have h : ∀ pre, pre.length=T →
      media D (fun post => marca (cruce_producto T (pre++post))) =
      MaximosGao.cruce ProductoGao.paso_producto abs 1 D
        (recorre ProductoGao.paso_producto pre 1) := by
    intro pre hp
    simp only [cruce_producto, ← hp, List.take_left, List.drop_left]
    exact media_cruza _ _ _ _ _
  rw [media_congr T _ _ h, media_recorre]
  rfl


end PalabrasGao
end
end

-- Adapted from SalidaPalabras.lean (Said Duran).
section
/- Primera salida como prefijo de la misma palabra de bits. -/

noncomputable section

namespace SalidaPalabrasGao

open CadenaCompletaGao RestoGao SupervivenciaGao PalabrasGao

theorem recorre_fuera (bs : List Bool) (z : Estado) (hz : RestoGao.interior z=false) :
    recorre paso_excursion bs z = z := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [recorre, paso_excursion, hz] using ih

theorem recorre_prefijo (bs : List Bool) (z : Estado) (hi : prefijo_interior z bs) :
    recorre paso_excursion bs z = recorre paso bs z := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih => simpa [recorre, paso_excursion, hi.1] using ih (paso z b) hi.2

theorem hijo_salida (z : Estado) (b : Bool) (hz : RestoGao.interior z=true) :
    RestoGao.interior (paso z b)=true ∨ ∃ d, paso z b=.vivo 1 d := by
  cases z with
  | fusion => simp [RestoGao.interior] at hz
  | vivo k c =>
    cases k with
    | zero => simp [RestoGao.interior] at hz
    | succ k =>
      cases k with
      | zero => simp [RestoGao.interior] at hz
      | succ k => exact hijo_interior_o_salida k c b

theorem primera_salida (bs : List Bool) (z : Estado) (hz : RestoGao.interior z=true)
    (hs : RestoGao.interior (recorre paso_excursion bs z)=false) :
    ∃ pre post d, bs=pre++post ∧ pre ≠ [] ∧ prefijo_interior z pre ∧
      recorre paso pre z=.vivo 1 d := by
  induction bs generalizing z with
  | nil => simp [recorre, hz] at hs
  | cons b bs ih =>
    have hpaso : paso_excursion z b=paso z b := by simp [paso_excursion, hz]
    simp only [recorre, hpaso] at hs
    rcases hijo_salida z b hz with hi | ⟨d,hd⟩
    · obtain ⟨pre,post,d,hbs,_,hp,he⟩ := ih (paso z b) hi hs
      refine ⟨b::pre,post,d,?_,by simp,?_,?_⟩
      · simp [hbs]
      · exact ⟨hz,hp⟩
      · exact he
    · exact ⟨[b],bs,d,rfl,by simp,⟨hz,True.intro⟩,hd⟩

theorem supervivencia_prefijo (pre post : List Bool) (z : Estado) (d : ℤ) (T : ℕ)
    (hp : prefijo_interior z pre) (he : recorre paso pre z=.vivo 1 d)
    (hs : RestoGao.interior (recorre paso_excursion ((pre++post).take T) z)=true) :
    T < pre.length := by
  by_contra h
  have ht : pre.length  ≤  T := by omega
  rw [List.take_append, List.take_of_length_le ht, recorre_append,
    recorre_prefijo pre z hp, he,
    recorre_fuera _ (.vivo 1 d) (by rfl)] at hs
  simp [RestoGao.interior] at hs

theorem producto_prefijo (T : ℕ) (pre post : List Bool) (ht : T  ≤  pre.length)
    (hp : ¬cruce_producto T (pre++post)) :
    |recorre ProductoGao.paso_producto pre 1|  ≤  1 := by
  unfold cruce_producto at hp
  have he : (pre++post).take T = pre.take T := by
    rw [List.take_append]
    simp [show T-pre.length=0 by omega]
  have hd : (pre++post).drop T=pre.drop T++post := by
    rw [List.drop_append]
    simp [show T-pre.length=0 by omega]
  rw [he, hd] at hp
  -- El cruce controla también el último estado del prefijo.
  have h := cruza_prefijo ProductoGao.paso_producto abs 1 (pre.drop T) post
    (recorre ProductoGao.paso_producto (pre.take T) 1) hp
  rw [← recorre_append, List.take_append_drop] at h
  exact h

theorem termino_inicial (T : ℕ) (pre post : List Bool) (c : ℤ)
    (ht : T  ≤  pre.length) (hp : ¬cruce_producto T (pre++post))
    (hc : ProductoGao.rho^T*|((c:ℝ)/9)|  ≤  1) :
    |(pre.map factor).prod*((c:ℝ)/9)|  ≤  1 := by
  have h := producto_prefijo T pre post ht hp
  rw [ProductoGao.producto_palabra] at h
  simp only [mul_one, abs_div, abs_of_nonneg (pow_nonneg
    (by norm_num [ProductoGao.rho] : (0:ℝ)  ≤  ProductoGao.rho) _)] at h
  have hp0 : 0 < ProductoGao.rho^pre.length := pow_pos (by norm_num [ProductoGao.rho]) _
  have hprod : |(pre.map factor).prod|  ≤  ProductoGao.rho^pre.length := by
    have hh := (div_le_iff₀ hp0).1 h
    simpa using hh
  have hpot : ProductoGao.rho^pre.length  ≤  ProductoGao.rho^T :=
    pow_le_pow_of_le_one (by norm_num [ProductoGao.rho]) (by norm_num [ProductoGao.rho]) ht
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hprod.trans hpot) (abs_nonneg _)).trans hc

def salida_buena (T : ℕ) (c : ℤ) (R : ℝ) (bs : List Bool) : Prop :=
  ∃ pre post d, bs=pre++post ∧ T<pre.length ∧
    prefijo_interior (.vivo 2 c) pre ∧ recorre paso pre (.vivo 2 c)=.vivo 1 d ∧
    |(d:ℝ)|  ≤  3*(R+1)

theorem salida_de_controles (T : ℕ) (c : ℤ) (R : ℝ) (bs : List Bool)
    (hi : RestoGao.interior (recorre paso_excursion (bs.take T) (.vivo 2 c))=true)
    (hs : RestoGao.interior (recorre paso_excursion bs (.vivo 2 c))=false)
    (hp : ¬cruce_producto T bs)
    (hw : ¬cruza paso_w (fun z => |z.resto|) R bs (RestoGao.inicial c))
    (hc : ProductoGao.rho^T*|((c:ℝ)/9)|  ≤  1) : salida_buena T c R bs := by
  obtain ⟨pre,post,d,hbs,_,hpre,he⟩ := primera_salida bs (.vivo 2 c) rfl hs
  rw [hbs] at hi hp hw
  have ht := supervivencia_prefijo pre post (.vivo 2 c) d T hpre he hi
  have hprod := termino_inicial T pre post c (by omega) hp hc
  have hresto := cruza_prefijo paso_w (fun z => |z.resto|) R pre post (RestoGao.inicial c) hw
  exact ⟨pre,post,d,hbs,ht,hpre,he,salida_controlada pre c d R hpre he hprod hresto⟩


end SalidaPalabrasGao
end
end

-- Adapted from Ventana.lean (Said Duran).
section
/- Ventana conjunta sobre una sola palabra; la resta no usa independencia. -/

noncomputable section
open Classical

namespace VentanaGao

open CadenaCompletaGao MomentosGao RestoGao SupervivenciaGao
open PalabrasGao SalidaPalabrasGao ProductoGao RelojGao

theorem resta_eventos (A B C D E : Prop) (h : A → ¬B → ¬C → ¬D → E) :
    marca A  ≤  marca E+marca B+marca C+marca D := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;>
    by_cases hd : D <;> by_cases he : E <;> norm_num [marca, ha, hb, hc, hd, he] at *

theorem marca_interior (z : Estado) : marca (RestoGao.interior z=true)=vivo z := by
  cases he : RestoGao.interior z <;> simp [marca, vivo, he]

def probabilidad_salida (T H : ℕ) (c : ℤ) (R : ℝ) : ℝ :=
  media H (fun bs => marca (salida_buena T c R bs))

theorem ventana_union (T D : ℕ) (c : ℤ) (R : ℝ)
    (hc : rho^T*|((c:ℝ)/9)|  ≤  1) :
    supervivencia T c  ≤  probabilidad_salida T (T+D) c R+
      supervivencia (T+D) c+cruce_desde T D+
      MaximosGao.cruce paso_w (fun z => |z.resto|) R (T+D) (RestoGao.inicial c) := by
  have hp : ∀ bs : List Bool,
      vivo (recorre paso_excursion (bs.take T) (.vivo 2 c))  ≤ 
        marca (salida_buena T c R bs)+vivo (recorre paso_excursion bs (.vivo 2 c))+
        marca (cruce_producto T bs)+
        marca (cruza paso_w (fun z => |z.resto|) R bs (RestoGao.inicial c)) := by
    intro bs
    have h := resta_eventos
      (RestoGao.interior (recorre paso_excursion (bs.take T) (.vivo 2 c))=true)
      (RestoGao.interior (recorre paso_excursion bs (.vivo 2 c))=true)
      (cruce_producto T bs)
      (cruza paso_w (fun z => |z.resto|) R bs (RestoGao.inicial c))
      (salida_buena T c R bs) (by
        intro hi hs hp hw
        have hs' : RestoGao.interior (recorre paso_excursion bs (.vivo 2 c))=false := by
          cases he : RestoGao.interior (recorre paso_excursion bs (.vivo 2 c)) <;> simp_all
        exact salida_de_controles T c R bs hi hs' hp hw hc)
    rw [marca_interior, marca_interior] at h
    exact h
  have hm := media_mono (T+D) _ _ (fun bs _ => hp bs)
  rw [media_take T D (fun bs => vivo (recorre paso_excursion bs (.vivo 2 c))),
    media_recorre, media_suma, media_suma, media_suma,
    media_recorre, media_producto, media_cruza] at hm
  exact hm

def radio (H : ℕ) (Q : ℝ) : ℝ := (128*((H:ℝ)+1)*Q)^2

theorem ventana_cota (T H : ℕ) (c : ℤ) (Q : ℝ) (hTH : T  ≤  H) (hQ : 0<Q)
    (hc : rho^T*|((c:ℝ)/9)|  ≤  1) :
    1/((T:ℝ)+1)-supervivencia H c-razon^T-1/(4*Q)  ≤ 
      probabilidad_salida T H c (radio H Q) := by
  have hu := ventana_union T (H-T) c (radio H Q) hc
  have he : T+(H-T)=H := by omega
  rw [he] at hu
  have hs := supervivencia_armonica T c
  have hp := producto_desde T (H-T)
  have hw := coste_resto_ventana H c Q hQ
  change MaximosGao.cruce paso_w (fun z => |z.resto|) (radio H Q) H
    (RestoGao.inicial c)  ≤  1/(4*Q) at hw
  linarith

theorem ventana_reloj (T L n a s : ℕ) (c : ℤ) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (ha : 2+Nat.log 2 (n+2)  ≤  a) (hTH : T  ≤  n*(a+s+1))
    (hc : rho^T*|((c:ℝ)/9)|  ≤  1) :
    1/((T:ℝ)+1)-(1/(L:ℝ)+((L:ℝ)-1)/(n:ℝ)+(n:ℝ)/(2:ℝ)^s)-razon^T-
      1/(4*((T:ℝ)+1))  ≤ 
      probabilidad_salida T (n*(a+s+1)) c (radio (n*(a+s+1)) ((T:ℝ)+1)) := by
  have hv := ventana_cota T (n*(a+s+1)) c ((T:ℝ)+1) hTH (by positivity) hc
  have hr := cola_excursion L n a s c hL hn ha
  linarith

theorem ventana_cuarto (T L n a s : ℕ) (c : ℤ) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (ha : 2+Nat.log 2 (n+2)  ≤  a) (hTH : T  ≤  n*(a+s+1))
    (hc : rho^T*|((c:ℝ)/9)|  ≤  1)
    (hr : 1/(L:ℝ)+((L:ℝ)-1)/(n:ℝ)+(n:ℝ)/(2:ℝ)^s  ≤  1/(4*((T:ℝ)+1)))
    (hp : razon^T  ≤  1/(4*((T:ℝ)+1))) :
    1/(4*((T:ℝ)+1))  ≤ 
      probabilidad_salida T (n*(a+s+1)) c (radio (n*(a+s+1)) ((T:ℝ)+1)) := by
  have h := ventana_reloj T L n a s c hL hn ha hTH hc
  have he : 1/((T:ℝ)+1)=4*(1/(4*((T:ℝ)+1))) := by field_simp
  linarith


end VentanaGao
end
end

-- Adapted from ParametrosVentana.lean (Said Duran).
section
/- Parámetros enteros de VH; no se usan aproximaciones decimales. -/

noncomputable section

namespace ParametrosVentanaGao

open ProductoGao VentanaGao


set_option maxRecDepth 20000 in
theorem producto_base : 4*(1024+1)*61^1024  ≤  (62:ℕ)^1024 := by decide

theorem producto_entero (T : ℕ) (hT : 1024  ≤  T) :
    4*(T+1)*61^T  ≤  62^T := by
  induction T, hT using Nat.le_induction with
  | base => exact producto_base
  | succ T hT ih =>
    have hcoef : 61*(T+2)  ≤  62*(T+1) := by omega
    have h1 := Nat.mul_le_mul_left 62 ih
    have h2 := Nat.mul_le_mul_right (4*61^T) hcoef
    rw [pow_succ, pow_succ]
    nlinarith

theorem producto_cuarto (T : ℕ) (hT : 1024  ≤  T) :
    razon^T  ≤  1/(4*((T:ℝ)+1)) := by
  have h : 4*((T:ℝ)+1)*(61:ℝ)^T  ≤  (62:ℝ)^T := by
    exact_mod_cast producto_entero T hT
  unfold razon
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<62^T)
    (by positivity : (0:ℝ)<4*((T:ℝ)+1))).2
  nlinarith

theorem contraccion_bloque : (rho^32*2:ℝ)  ≤  1 := by norm_num [rho]

theorem contraccion_entera (m T : ℕ) (c : ℤ) (hT : 32*m  ≤  T)
    (hc : |(c:ℝ)|  ≤  (2:ℝ)^m) : rho^T*|((c:ℝ)/9)|  ≤  1 := by
  have hpow : rho^T  ≤  rho^(32*m) :=
    pow_le_pow_of_le_one (by norm_num [rho]) (by norm_num [rho]) hT
  have habs : |((c:ℝ)/9)|  ≤  (2:ℝ)^m := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<9)]
    have hn := abs_nonneg (c:ℝ)
    linarith
  have hprod : rho^(32*m)*(2:ℝ)^m  ≤  1 := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ (by norm_num [rho]) contraccion_bloque
  exact (mul_le_mul hpow habs (abs_nonneg _) (pow_nonneg (by norm_num [rho]) _)).trans hprod

def m_inicial (c : ℤ) : ℕ := Nat.clog 2 (2+c.natAbs)
def tiempo (c : ℤ) : ℕ := 32*max 32 (m_inicial c)
def techo (T : ℕ) : ℕ := 16*(T+1)
def cantidad (T : ℕ) : ℕ := (techo T)^2
def umbral (T : ℕ) : ℕ := 2+Nat.log 2 (cantidad T+2)
def margen (T : ℕ) : ℕ := 3*Nat.clog 2 (cantidad T+1)
def horizonte (T : ℕ) : ℕ := cantidad T*(umbral T+margen T+1)

theorem tiempo_minimo (c : ℤ) : 1024  ≤  tiempo c := by
  have h := le_max_left 32 (m_inicial c)
  unfold tiempo
  omega

theorem contraccion_inicial (c : ℤ) : rho^(tiempo c)*|((c:ℝ)/9)|  ≤  1 := by
  apply contraccion_entera (m_inicial c) (tiempo c) c
  · unfold tiempo
    exact Nat.mul_le_mul_left 32 (le_max_right _ _)
  · have h := Nat.le_pow_clog (by decide : 1<2) (2+c.natAbs)
    have hn : c.natAbs  ≤  2^(m_inicial c) := by unfold m_inicial; omega
    have hr : (c.natAbs:ℝ)  ≤  (2:ℝ)^(m_inicial c) := by exact_mod_cast hn
    simpa using hr

theorem margen_cubo (n : ℕ) : n^3  ≤  2^(3*Nat.clog 2 (n+1)) := by
  have h := Nat.le_pow_clog (by decide : 1<2) (n+1)
  have hp := Nat.pow_le_pow_left (show n  ≤  2^Nat.clog 2 (n+1) by omega) 3
  simpa only [← pow_mul, Nat.mul_comm] using hp

theorem coste_margen (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)/(2:ℝ)^(3*Nat.clog 2 (n+1))  ≤  1/(n:ℝ)^2 := by
  have hd : (n:ℝ)^3  ≤  (2:ℝ)^(3*Nat.clog 2 (n+1)) := by exact_mod_cast margen_cubo n
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

theorem coste_reloj (T : ℕ) :
    1/(techo T:ℝ)+((techo T:ℝ)-1)/(cantidad T:ℝ)+
      (cantidad T:ℝ)/(2:ℝ)^(margen T)  ≤  1/(4*((T:ℝ)+1)) := by
  have hn : 1  ≤  cantidad T := by
    have hp : 0 < cantidad T := by unfold cantidad techo; positivity
    omega
  have hm := coste_margen (cantidad T) hn
  change (cantidad T:ℝ)/(2:ℝ)^(margen T)  ≤  1/(cantidad T:ℝ)^2 at hm
  have hQ : 0<(T:ℝ)+1 := by positivity
  have hbase : 1/(techo T:ℝ)+((techo T:ℝ)-1)/(cantidad T:ℝ)+
      1/(cantidad T:ℝ)^2  ≤  1/(4*((T:ℝ)+1)) := by
    simp only [techo, cantidad, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    field_simp
    nlinarith [sq_nonneg (T:ℝ)]
  linarith

theorem horizonte_posterior (T : ℕ) : T  ≤  horizonte T := by
  have hn : T  ≤  cantidad T := by unfold cantidad techo; nlinarith
  have hh : cantidad T  ≤  cantidad T*(umbral T+margen T+1) := by nlinarith
  exact hn.trans hh

theorem ventana_contraccion (T : ℕ) (c : ℤ) (hT : 1024 ≤ T)
    (hc : rho^T*|((c:ℝ)/9)|  ≤  1) :
    1/(4*((T:ℝ)+1))  ≤  probabilidad_salida T (horizonte T) c
      (radio (horizonte T) ((T:ℝ)+1)) := by
  apply ventana_cuarto T (techo T) (cantidad T) (umbral T) (margen T) c
  · unfold techo; omega
  · have hp : 0 < cantidad T := by unfold cantidad techo; positivity
    omega
  · exact le_rfl
  · exact horizonte_posterior _
  · exact hc
  · exact coste_reloj _
  · exact producto_cuarto _ hT

theorem ventana_explicita (c : ℤ) :
    1/(4*((tiempo c:ℝ)+1))  ≤  probabilidad_salida (tiempo c) (horizonte (tiempo c)) c
      (radio (horizonte (tiempo c)) ((tiempo c:ℝ)+1)) :=
  ventana_contraccion _ c (tiempo_minimo c) (contraccion_inicial c)

/- Los ensayos pueden fijar sus parámetros con una cota C conocida al inicio. -/
theorem ventana_uniforme (C c : ℤ) (hc : |(c:ℝ)|  ≤  |(C:ℝ)|) :
    1/(4*((tiempo C:ℝ)+1))  ≤  probabilidad_salida (tiempo C) (horizonte (tiempo C)) c
      (radio (horizonte (tiempo C)) ((tiempo C:ℝ)+1)) := by
  apply ventana_contraccion _ c (tiempo_minimo C)
  have hdiv : |((c:ℝ)/9)|  ≤  |((C:ℝ)/9)| := by
    rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right hc (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left hdiv (pow_nonneg (by norm_num [rho]) _)).trans
    (contraccion_inicial C)


end ParametrosVentanaGao
end
end

-- Adapted from Hormigas.lean (Said Duran).
section
/- Palabras de absorción para la transición entera original.
   Se conserva el signo del offset y sólo se normaliza el gap en k=0. -/

namespace HormigasGao

open CadenaCompletaGao RestoGao PalabrasGao

theorem mag_mitad (c : ℤ) (hc : c%2=0) : 2*mag (c/2)=mag c := by
  unfold mag
  split <;> split <;> omega

theorem dividir_offset (m : ℕ) (c : ℤ) (hc : c ≠ 0) (hm : mag c<(2:ℤ)^m) :
    ∃ bs d, bs.length ≤ m ∧ d%2=1 ∧ mag d ≤ mag c ∧
      (c<0 → d<0) ∧ recorre paso bs (.vivo 1 c)=.vivo 1 d := by
  induction m generalizing c with
  | zero => simp only [pow_zero] at hm; unfold mag at hm; split at hm <;> omega
  | succ m ih =>
    by_cases hp : c%2=0
    · have he := mag_mitad c hp
      have hn : c/2 ≠ 0 := by omega
      have hlim : mag (c/2)<(2:ℤ)^m := by rw [pow_succ] at hm; omega
      obtain ⟨bs,d,hl,hd,hmag,hneg,hrec⟩ := ih (c/2) hn hlim
      refine ⟨false::bs,d,by simp; omega,hd,?_,?_,?_⟩
      · have hpos := mag_no_negativa (c/2); omega
      · intro h; exact hneg (by omega)
      · simpa [recorre, paso, hp] using hrec
    · exact ⟨[],c,by simp,by omega,le_rfl,fun h => h,rfl⟩

theorem gap_uno : recorre paso [false,false,true] (.vivo 0 1)=.fusion := by
  decide

/- Un viaje consume a lo sumo m+3 bits y reduce el gap por 5/6,
   salvo que ya alcance la fusión. -/
theorem viaje (m : ℕ) (g : ℤ) (hg : 1 ≤ g) (hm : g<(2:ℤ)^m) :
    ∃ bs z, bs.length ≤ m+3 ∧ recorre paso bs (.vivo 0 g)=z ∧
      (z=.fusion ∨ ∃ d, 1 ≤ d ∧ d ≤ g ∧ 6*d ≤ 5*g ∧ z=.vivo 0 d) := by
  by_cases h1 : g=1
  · subst g
    exact ⟨[false,false,true],.fusion,by simp,gap_uno,Or.inl rfl⟩
  by_cases hp : g%2=0
  · refine ⟨[false],.vivo 0 (g/2),by simp,by simp [recorre,paso,hp],Or.inr ?_⟩
    exact ⟨g/2,by omega,by omega,by omega,rfl⟩
  · have h3 : 3 ≤ g := by omega
    let c : ℤ := (1-3*g)/2
    have hc : c<0 := by dsimp [c]; omega
    have hmag : mag c<(2:ℤ)^(m+1) := by
      dsimp [c]
      rw [pow_succ]
      unfold mag
      split <;> omega
    obtain ⟨bs,d,hl,hd,hmd,hneg,hrec⟩ := dividir_offset (m+1) c (by omega) hmag
    have hdneg := hneg hc
    have hde : d ≠ 1 := by omega
    have hpar : d%2 ≠ 0 := by omega
    let nuevo : ℤ := mag ((d-1)/2)
    have hn : 1 ≤ nuevo ∧ nuevo ≤ g ∧ 6*nuevo ≤ 5*g := by
      have hm' : -d  ≤  -c := by simpa [mag,hdneg,hc] using hmd
      have hmitad : (d-1)/2<0 := by omega
      simp only [nuevo,mag,if_pos hmitad]
      dsimp [c] at hm'
      omega
    refine ⟨true::(bs++[true]),.vivo 0 nuevo,?_,?_,Or.inr ⟨nuevo,hn.1,hn.2.1,hn.2.2,rfl⟩⟩
    · simp only [List.length_cons,List.length_append,List.length_nil]
      omega
    · simp only [recorre,paso,hp,if_false,if_true]
      change recorre paso (bs++[true]) (.vivo 1 c)=.vivo 0 nuevo
      rw [recorre_append,hrec]
      simp [recorre,paso,hpar,hde,nuevo]

theorem viajes (j m : ℕ) (g : ℤ) (hg : 1 ≤ g) (hm : g<(2:ℤ)^m) :
    ∃ bs z, bs.length ≤ j*(m+3) ∧ recorre paso bs (.vivo 0 g)=z ∧
      (z=.fusion ∨ ∃ d, 1 ≤ d ∧ d ≤ g ∧ (6:ℤ)^j*d ≤ 5^j*g ∧ z=.vivo 0 d) := by
  induction j generalizing g with
  | zero => exact ⟨[],.vivo 0 g,by simp,rfl,Or.inr ⟨g,hg,le_rfl,by simp,rfl⟩⟩
  | succ j ih =>
    obtain ⟨pre,z,hl,hr,hz⟩ := viaje m g hg hm
    rcases hz with hz | ⟨d,hd,hdg,hcontr,hz⟩
    · refine ⟨pre,z,?_,hr,Or.inl hz⟩
      nlinarith
    · rw [hz] at hr
      obtain ⟨post,w,hlp,hrp,hw⟩ := ih d hd (lt_of_le_of_lt hdg hm)
      refine ⟨pre++post,w,?_,?_,?_⟩
      · simp only [List.length_append]
        nlinarith
      · rw [recorre_append,hr,hrp]
      · rcases hw with hw | ⟨e,he,hed,hpow,hw⟩
        · exact Or.inl hw
        · refine Or.inr ⟨e,he,hed.trans hdg,?_,hw⟩
          have h5 := mul_le_mul_of_nonneg_left hcontr (pow_nonneg (by norm_num : (0:ℤ) ≤ 5) j)
          have h6 := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℤ) ≤ 6)
          rw [pow_succ,pow_succ]
          nlinarith

theorem absorcion_gap (m : ℕ) (g : ℤ) (hg : 1 ≤ g) (hm : g<(2:ℤ)^m) :
    ∃ bs, bs.length ≤ 4*m*(m+3)+3 ∧ recorre paso bs (.vivo 0 g)=.fusion := by
  induction m generalizing g with
  | zero => norm_num at hm; omega
  | succ m ih =>
    obtain ⟨pre,z,hl,hr,hz⟩ := viajes 4 (m+1) g hg hm
    rcases hz with hz | ⟨d,hd,_,hcontr,hz⟩
    · refine ⟨pre,?_,hr.trans hz⟩
      nlinarith
    · have hsmall : d<(2:ℤ)^m := by
        norm_num at hcontr
        rw [pow_succ] at hm
        have hpos : 0<(2:ℤ)^m := pow_pos (by decide) _
        omega
      obtain ⟨post,hlp,hrp⟩ := ih d hd hsmall
      refine ⟨pre++post,?_,?_⟩
      · simp only [List.length_append]
        nlinarith
      · rw [recorre_append,hr,hz,hrp]

theorem absorcion_offset (m : ℕ) (c : ℤ) (hm : mag c<(2:ℤ)^m) :
    ∃ bs, bs.length ≤ 16*(m+1)^2 ∧ recorre paso bs (.vivo 1 c)=.fusion := by
  by_cases hc : c=0
  · subst c
    refine ⟨[true,true,false,false,true],?_,by decide⟩
    simp only [List.length_cons,List.length_nil]
    have hp : 0<(m+1)^2 := by positivity
    omega
  obtain ⟨pre,d,hl,hd,hmag,_,hr⟩ := dividir_offset m c hc hm
  by_cases h1 : d=1
  · refine ⟨pre++[true],?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]
      nlinarith
    · rw [recorre_append,hr,h1]
      decide
  · let g : ℤ := mag ((d-1)/2)
    have hg : 1 ≤ g ∧ g ≤ mag d := by
      dsimp [g]
      unfold mag
      split <;> split <;> omega
    obtain ⟨post,hlp,hrp⟩ := absorcion_gap m g hg.1 (lt_of_le_of_lt (hg.2.trans hmag) hm)
    refine ⟨pre++(true::post),?_,?_⟩
    · simp only [List.length_append,List.length_cons]
      nlinarith
    · rw [recorre_append,hr]
      simpa [recorre,paso,show ¬d%2=0 by omega,h1,g] using hrp

def longitud (c : ℤ) : ℕ := 16*(Nat.clog 2 (2+c.natAbs)+1)^2

theorem longitud_mono (c : ℤ) (G : ℕ) (hc : c.natAbs ≤ G) :
    longitud c  ≤  16*(Nat.clog 2 (G+2)+1)^2 := by
  have hlog := Nat.clog_mono_right 2 (show 2+c.natAbs ≤ G+2 by omega)
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)

theorem palabra_hormigas (c : ℤ) :
    ∃ bs, bs.length ≤ longitud c ∧ recorre paso bs (.vivo 1 c)=.fusion := by
  have h := Nat.le_pow_clog (by decide : 1<2) (2+c.natAbs)
  have he : mag c=(c.natAbs:ℤ) := by
    rw [Int.natCast_natAbs]
    unfold mag
    split <;> simp_all [abs_of_neg,abs_of_nonneg]
  apply absorcion_offset (Nat.clog 2 (2+c.natAbs)) c
  rw [he]
  exact_mod_cast (show c.natAbs<2^Nat.clog 2 (2+c.natAbs) by omega)


end HormigasGao
end

-- Adapted from Ensayo.lean (Said Duran).
section
/- Absorción a horizonte fijo después de una oportunidad de primera salida. -/

noncomputable section

namespace EnsayoGao

open CadenaCompletaGao MomentosGao RestoGao SupervivenciaGao
open PalabrasGao SalidaPalabrasGao VentanaGao ParametrosVentanaGao HormigasGao

def fusion (z : Estado) : ℝ := if z=.fusion then 1 else 0
def probabilidad_fusion (n : ℕ) (z : Estado) : ℝ := promedio paso fusion n z

theorem fusion_no_negativa (z : Estado) : 0 ≤ fusion z := by unfold fusion; split <;> norm_num

theorem probabilidad_no_negativa (n : ℕ) (z : Estado) : 0 ≤ probabilidad_fusion n z :=
  promedio_no_negativo paso fusion fusion_no_negativa n z

theorem fusion_absorbente (n : ℕ) : probabilidad_fusion n .fusion=1 := by
  induction n with
  | zero => simp [probabilidad_fusion,promedio,fusion]
  | succ n ih => simpa [probabilidad_fusion,promedio,paso] using ih

theorem palabra_piso (bs : List Bool) (n : ℕ) (z : Estado)
    (hl : bs.length ≤ n) (hf : recorre paso bs z=.fusion) :
    1/(2:ℝ)^bs.length  ≤  probabilidad_fusion n z := by
  induction bs generalizing n z with
  | nil =>
    simp only [recorre] at hf
    subst z
    simp [fusion_absorbente]
  | cons b bs ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      have hi := ih n (paso z b) (by simp only [List.length_cons] at hl; omega) hf
      have h0 := probabilidad_no_negativa n (paso z false)
      have h1 := probabilidad_no_negativa n (paso z true)
      have hp : probabilidad_fusion (n+1) z=
          (probabilidad_fusion n (paso z false)+probabilidad_fusion n (paso z true))/2 := rfl
      rw [hp]
      simp only [List.length_cons,pow_succ]
      have he : 1/((2:ℝ)^bs.length*2)=(1/(2:ℝ)^bs.length)/2 := by ring
      rw [he]
      cases b <;> linarith

theorem palabra_piso_uniforme (bs : List Bool) (D n : ℕ) (z : Estado)
    (hl : bs.length ≤ D) (hn : D ≤ n) (hf : recorre paso bs z=.fusion) :
    1/(2:ℝ)^D  ≤  probabilidad_fusion n z := by
  have hp : (2:ℝ)^bs.length ≤ (2:ℝ)^D := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) hl)
  exact (one_div_le_one_div_of_le (by positivity) hp).trans
    (palabra_piso bs n z (hl.trans hn) hf)

def premio (G : ℕ) : Estado → ℝ
  | .vivo 1 c => if c.natAbs ≤ G then 1 else 0
  | _ => 0

theorem premio_no_negativo (G : ℕ) (z : Estado) : 0 ≤ premio G z := by
  cases z with
  | fusion => simp [premio]
  | vivo k c => cases k with
    | zero => simp [premio]
    | succ k => cases k <;> simp [premio]; split <;> norm_num

theorem premio_piso (G D n : ℕ) (hD : 16*(Nat.clog 2 (G+2)+1)^2 ≤ D) (hn : D ≤ n)
    (z : Estado) : (1/(2:ℝ)^D)*premio G z  ≤  probabilidad_fusion n z := by
  cases z with
  | fusion => simpa [premio] using probabilidad_no_negativa n .fusion
  | vivo k c =>
    cases k with
    | zero => simpa [premio] using probabilidad_no_negativa n (.vivo 0 c)
    | succ k =>
      cases k with
      | succ k => simpa [premio] using probabilidad_no_negativa n (.vivo (k+2) c)
      | zero =>
        by_cases hc : c.natAbs ≤ G
        · simp only [premio,hc,if_true,mul_one]
          obtain ⟨bs,hl,hf⟩ := palabra_hormigas c
          exact palabra_piso_uniforme bs D n (.vivo 1 c)
            (hl.trans ((longitud_mono c G hc).trans hD)) hn hf
        · simpa [premio,hc] using probabilidad_no_negativa n (.vivo 1 c)

theorem promedio_quieto {S : Type} (p : S → Bool → S) (f : S → ℝ) (n : ℕ) (z : S)
    (hp : ∀ b, p z b=z) : promedio p f n z=f z := by
  induction n with
  | zero => rfl
  | succ n ih => simp [promedio,hp,ih]

theorem relevo (H G D : ℕ) (hD : 16*(Nat.clog 2 (G+2)+1)^2 ≤ D) (z : Estado) :
    (1/(2:ℝ)^D)*promedio paso_excursion (premio G) H z  ≤ 
      probabilidad_fusion (H+D) z := by
  induction H generalizing z with
  | zero => simpa [promedio] using premio_piso G D D hD le_rfl z
  | succ H ih =>
    by_cases hi : RestoGao.interior z=true
    · have h0 := ih (paso z false)
      have h1 := ih (paso z true)
      simp only [promedio,paso_excursion,hi,if_true,Nat.succ_add]
      change (1/(2:ℝ)^D)*((promedio paso_excursion (premio G) H (paso z false)+
        promedio paso_excursion (premio G) H (paso z true))/2)  ≤ 
        (probabilidad_fusion (H+D) (paso z false)+probabilidad_fusion (H+D) (paso z true))/2
      linarith
    · have hq : ∀ b, paso_excursion z b=z := by intro b; simp [paso_excursion,hi]
      rw [promedio_quieto _ _ _ _ hq]
      exact premio_piso G D (H+1+D) hD (by omega) z

theorem salida_premio (T G : ℕ) (c : ℤ) (R : ℝ) (hG : 3*(R+1) ≤ (G:ℝ)) (bs : List Bool) :
    marca (salida_buena T c R bs)  ≤  premio G (recorre paso_excursion bs (.vivo 2 c)) := by
  classical
  by_cases hs : salida_buena T c R bs
  · obtain ⟨pre,post,d,hbs,_,hi,he,hd⟩ := hs
    have hdn : d.natAbs ≤ G := by
      have hr : (d.natAbs:ℝ) ≤ (G:ℝ) := by simpa using hd.trans hG
      exact_mod_cast hr
    have hf : recorre paso_excursion bs (.vivo 2 c)=.vivo 1 d := by
      rw [hbs,recorre_append,recorre_prefijo pre _ hi,he,recorre_fuera _ _ (by rfl)]
    have hmarca : marca (salida_buena T c R bs)=1 := by
      apply if_pos
      exact ⟨pre,post,d,hbs,by assumption,hi,he,hd⟩
    rw [hmarca,hf]
    simp [premio,hdn]
  · simpa [marca,hs] using premio_no_negativo G (recorre paso_excursion bs (.vivo 2 c))

theorem salida_a_fusion (T H G D : ℕ) (c : ℤ) (R : ℝ)
    (hG : 3*(R+1) ≤ (G:ℝ)) (hD : 16*(Nat.clog 2 (G+2)+1)^2 ≤ D) :
    (1/(2:ℝ)^D)*probabilidad_salida T H c R  ≤  probabilidad_fusion (H+D) (.vivo 2 c) := by
  have hm := media_mono H _ _ (fun bs _ => salida_premio T G c R hG bs)
  rw [media_recorre] at hm
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans (relevo H G D hD (.vivo 2 c))

def gap_salida (T : ℕ) : ℕ := 3*((128*(horizonte T+1)*(T+1))^2+1)
def duracion_palabra (T : ℕ) : ℕ := 16*(Nat.clog 2 (gap_salida T+2)+1)^2

theorem gap_radio (T : ℕ) :
    3*(radio (horizonte T) ((T:ℝ)+1)+1)=(gap_salida T:ℝ) := by
  simp [gap_salida,radio]

theorem ensayo_uniforme (C c : ℤ) (hc : |(c:ℝ)| ≤ |(C:ℝ)|) :
    (1/(2:ℝ)^(duracion_palabra (tiempo C)))/(4*((tiempo C:ℝ)+1))  ≤ 
      probabilidad_fusion (horizonte (tiempo C)+duracion_palabra (tiempo C)) (.vivo 2 c) := by
  have hv := ventana_uniforme C c hc
  have hf := salida_a_fusion (tiempo C) (horizonte (tiempo C)) (gap_salida (tiempo C))
    (duracion_palabra (tiempo C)) c (radio (horizonte (tiempo C)) ((tiempo C:ℝ)+1))
    (le_of_eq (gap_radio _)) le_rfl
  have hm := mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 1/(2:ℝ)^(duracion_palabra (tiempo C)))
  calc
    _ = (1/(2:ℝ)^(duracion_palabra (tiempo C)))*(1/(4*((tiempo C:ℝ)+1))) := by ring
    _  ≤  _ := hm.trans hf


end EnsayoGao
end
end

-- Adapted from Repeticion.lean (Said Duran).
section
/- Búsqueda truncada y bloques admitidos por información presente. -/

noncomputable section

namespace RepeticionGao

open MomentosGao
open RestoGao PalabrasGao

variable {S : Type}

def indicador (b : Bool) : ℝ := if b then 1 else 0

def busca (paso : S → Bool → S) (guardia vivo : S → Bool) (reinicio : S → S)
    (W : ℕ) (continuar : ℕ → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | h+1, z => if guardia z && decide (W ≤ h+1) then
      promedio paso (fun w => if vivo w then continuar (h+1-W) (reinicio w) else 0) W z
    else (busca paso guardia vivo reinicio W continuar h (paso z false)+
      busca paso guardia vivo reinicio W continuar h (paso z true))/2

def fallos (paso : S → Bool → S) (guardia vivo : S → Bool) (reinicio : S → S)
    (W : ℕ) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 1
  | j+1, h, z => busca paso guardia vivo reinicio W
      (fun t w => fallos paso guardia vivo reinicio W j t w) h z

theorem busca_cota (paso : S → Bool → S) (guardia vivo : S → Bool) (reinicio : S → S)
    (W : ℕ) (continuar : ℕ → S → ℝ) (p M : ℝ) (hp : p ≤ 1) (hM : 0 ≤ M)
    (hc : ∀ h z, continuar h z ≤ M)
    (hr : ∀ z, guardia z=true → promedio paso (fun w => indicador (vivo w)) W z ≤ 1-p)
    (h : ℕ) (z : S) : busca paso guardia vivo reinicio W continuar h z ≤ (1-p)*M := by
  induction h generalizing z with
  | zero => simp only [busca]; exact mul_nonneg (by linarith) hM
  | succ h ih =>
    by_cases hg : (guardia z && decide (W ≤ h+1))=true
    · have hg' : guardia z=true := (Bool.and_eq_true_iff.mp hg).1
      have hf : ∀ w, (if vivo w then continuar (h+1-W) (reinicio w) else 0) ≤ 
          M*indicador (vivo w) := by
        intro w
        cases vivo w <;> simp [indicador,hc]
      have hm := promedio_mono paso _ _ hf W z
      rw [promedio_escalar] at hm
      have hb := mul_le_mul_of_nonneg_left (hr z hg') hM
      simp only [busca,hg,if_true]
      nlinarith
    · simp only [busca,hg,Bool.false_eq_true,if_false]
      have h0 := ih (paso z false)
      have h1 := ih (paso z true)
      linarith

theorem fallos_cota (paso : S → Bool → S) (guardia vivo : S → Bool) (reinicio : S → S)
    (W : ℕ) (p : ℝ) (hp : p ≤ 1)
    (hr : ∀ z, guardia z=true → promedio paso (fun w => indicador (vivo w)) W z ≤ 1-p)
    (j h : ℕ) (z : S) : fallos paso guardia vivo reinicio W j h z ≤ (1-p)^j := by
  induction j generalizing h z with
  | zero => simp [fallos]
  | succ j ih =>
    have hc := busca_cota paso guardia vivo reinicio W
      (fun t w => fallos paso guardia vivo reinicio W j t w)
      p ((1-p)^j) hp (pow_nonneg (by linarith) _) ih hr h z
    simpa [fallos,pow_succ,mul_comm] using hc

def busca_palabra (paso : S → Bool → S) (guardia vivo : S → Bool) (reinicio : S → S)
    (W : ℕ) (continuar : List Bool → S → Bool) : List Bool → S → Bool
  | [], _ => false
  | b::bs, z => if guardia z && decide (W ≤ (b::bs).length) then
      let w := recorre paso ((b::bs).take W) z
      vivo w && continuar ((b::bs).drop W) (reinicio w)
    else busca_palabra paso guardia vivo reinicio W continuar bs (paso z b)

def fallos_palabra (paso : S → Bool → S) (guardia vivo : S → Bool) (reinicio : S → S)
    (W : ℕ) : ℕ → List Bool → S → Bool
  | 0, _, _ => true
  | j+1, bs, z => busca_palabra paso guardia vivo reinicio W
      (fun post w => fallos_palabra paso guardia vivo reinicio W j post w) bs z

theorem busca_admite (paso : S → Bool → S) (guardia vivo : S → Bool) (reinicio : S → S)
    (W : ℕ) (hW : 1 ≤ W) (continuar : List Bool → S → Bool) (bs : List Bool) (z : S)
    (hg : guardia z=true) (hw : W ≤ bs.length) :
    busca_palabra paso guardia vivo reinicio W continuar bs z=
      (vivo (recorre paso (bs.take W) z) &&
        continuar (bs.drop W) (reinicio (recorre paso (bs.take W) z))) := by
  cases bs with
  | nil => simp at hw; omega
  | cons b bs =>
    simp only [List.length_cons] at hw
    simp [busca_palabra,hg,hw]

theorem media_busca (paso : S → Bool → S) (guardia vivo : S → Bool) (reinicio : S → S)
    (W : ℕ) (hW : 1 ≤ W) (continuar : List Bool → S → Bool) (h : ℕ) (z : S) :
    media h (fun bs => indicador (busca_palabra paso guardia vivo reinicio W continuar bs z)) =
      busca paso guardia vivo reinicio W
        (fun n w => media n (fun post => indicador (continuar post w))) h z := by
  induction h generalizing z with
  | zero => simp [media,busca_palabra,indicador,busca]
  | succ h ih =>
    by_cases hg : (guardia z && decide (W ≤ h+1))=true
    · have hguard := (Bool.and_eq_true_iff.mp hg).1
      have htiempo : W ≤ h+1 := by simpa using (Bool.and_eq_true_iff.mp hg).2
      have hsum : W+(h+1-W)=h+1 := by omega
      let f : List Bool → ℝ := fun bs =>
        if vivo (recorre paso (bs.take W) z) then
          indicador (continuar (bs.drop W) (reinicio (recorre paso (bs.take W) z))) else 0
      have he : media (h+1) (fun bs => indicador
          (busca_palabra paso guardia vivo reinicio W continuar bs z))=media (h+1) f := by
        apply media_congr
        intro bs hbs
        rw [busca_admite paso guardia vivo reinicio W hW continuar bs z hguard (by omega)]
        cases hv : vivo (recorre paso (bs.take W) z) <;> simp [f,indicador,hv]
      rw [he]
      rw [show media (h+1) f=media (W+(h+1-W)) f by rw [hsum],media_append]
      have hf : ∀ pre, pre.length=W → media (h+1-W) (fun post => f (pre++post))=
          (if vivo (recorre paso pre z) then media (h+1-W)
            (fun post => indicador (continuar post (reinicio (recorre paso pre z)))) else 0) := by
        intro pre hp
        simp only [f,←hp,List.take_left,List.drop_left]
        cases vivo (recorre paso pre z) <;> simp [media_constante]
      rw [media_congr W _ _ hf,
        media_recorre paso (fun w => if vivo w then
          media (h+1-W) (fun post => indicador (continuar post (reinicio w))) else 0) W z]
      simp only [busca,hg,if_true]
    · have he (b : Bool) : media h (fun bs => indicador
          (busca_palabra paso guardia vivo reinicio W continuar (b::bs) z))=
          media h (fun bs => indicador
            (busca_palabra paso guardia vivo reinicio W continuar bs (paso z b))) := by
        apply media_congr
        intro bs hbs
        simp [busca_palabra,hbs,hg]
      rw [media,he false,he true,ih,ih]
      simp only [busca,hg,Bool.false_eq_true,if_false]

theorem media_fallos (paso : S → Bool → S) (guardia vivo : S → Bool) (reinicio : S → S)
    (W : ℕ) (hW : 1 ≤ W) (j h : ℕ) (z : S) :
    media h (fun bs => indicador (fallos_palabra paso guardia vivo reinicio W j bs z))=
      fallos paso guardia vivo reinicio W j h z := by
  induction j generalizing h z with
  | zero => simp [fallos_palabra,indicador,media_constante,fallos]
  | succ j ih =>
    simp only [fallos_palabra,media_busca paso guardia vivo reinicio W hW,ih,fallos]


end RepeticionGao
end
end

-- Adapted from Guardias.lean (Said Duran).
section
/- La bandera marca únicamente un paso k=1 -> k=2 de la cadena original. -/

noncomputable section

namespace GuardiasGao

open CadenaCompletaGao MomentosGao EnsayoGao ParametrosVentanaGao RepeticionGao

abbrev EstadoEnsayo := Estado × Bool

def entrada : Estado → Estado → Bool
  | .vivo 1 _, .vivo 2 _ => true
  | _, _ => false

def paso_ensayo (z : EstadoEnsayo) (b : Bool) : EstadoEnsayo :=
  (paso z.1 b, entrada z.1 (paso z.1 b))

def reinicio (z : EstadoEnsayo) : EstadoEnsayo := (z.1,false)

def guardia (C : ℕ) (z : EstadoEnsayo) : Bool := z.2 && match z.1 with
  | .vivo 2 c => decide (c.natAbs ≤ C)
  | _ => false

def vivo (z : EstadoEnsayo) : Bool := decide (z.1 ≠ .fusion)
def duracion (C : ℕ) : ℕ := horizonte (tiempo (C:ℤ))+duracion_palabra (tiempo (C:ℤ))
def riesgo (C : ℕ) : ℝ :=
  (1/(2:ℝ)^(duracion_palabra (tiempo (C:ℤ))))/(4*((tiempo (C:ℤ):ℝ)+1))

theorem media_base (h : ℕ) (f : Estado → ℝ) (z : EstadoEnsayo) :
    promedio paso_ensayo (fun w => f w.1) h z=promedio paso f h z.1 := by
  induction h generalizing z with
  | zero => rfl
  | succ h ih => simp only [promedio,ih,paso_ensayo]

theorem guardia_estado (C : ℕ) (z : EstadoEnsayo) (hg : guardia C z=true) :
    ∃ c, z.1=.vivo 2 c ∧ c.natAbs ≤ C := by
  have h := (Bool.and_eq_true_iff.mp hg).2
  cases he : z.1 with
  | fusion => simp [he] at h
  | vivo k c =>
    cases k with
    | zero => simp [he] at h
    | succ k =>
      cases k with
      | zero => simp [he] at h
      | succ k =>
        cases k with
        | zero => exact ⟨c,rfl,by simpa [he] using h⟩
        | succ k => simp [he] at h

theorem complemento (h : ℕ) (z : EstadoEnsayo) :
    promedio paso_ensayo (fun w => indicador (vivo w)) h z+probabilidad_fusion h z.1=1 := by
  have he : ∀ w : EstadoEnsayo, indicador (vivo w)+fusion w.1=1 := by
    intro w
    by_cases hw : w.1=.fusion <;> simp [RepeticionGao.indicador,vivo,fusion,hw]
  have hm := promedio_mono paso_ensayo (fun w => indicador (vivo w)+fusion w.1)
    (fun _ => 1) (fun w => le_of_eq (he w)) h z
  have hm' := promedio_mono paso_ensayo (fun _ => 1)
    (fun w => indicador (vivo w)+fusion w.1) (fun w => le_of_eq (he w).symm) h z
  rw [BandaGao.promedio_suma,media_base,promedio_constante] at hm hm'
  exact le_antisymm hm hm'

theorem riesgo_no_negativo (C : ℕ) : 0 ≤ riesgo C := by unfold riesgo; positivity

theorem riesgo_menor_uno (C : ℕ) : riesgo C ≤ 1 := by
  have he := ensayo_uniforme (C:ℤ) 0 (by simp)
  have hm := promedio_mono paso fusion (fun _ => 1)
    (fun z => by unfold fusion; split <;> norm_num) (duracion C) (.vivo 2 0)
  rw [promedio_constante] at hm
  exact he.trans hm

theorem fallo_bloque (C : ℕ) (z : EstadoEnsayo) (hg : guardia C z=true) :
    promedio paso_ensayo (fun w => indicador (vivo w)) (duracion C) z ≤ 1-riesgo C := by
  obtain ⟨c,he,hc⟩ := guardia_estado C z hg
  have hreal : |(c:ℝ)| ≤ |((C:ℤ):ℝ)| := by
    have hn : (c.natAbs:ℝ) ≤ (C:ℝ) := by exact_mod_cast hc
    simpa using hn
  have hp := ensayo_uniforme (C:ℤ) c hreal
  have hm := complemento (duracion C) z
  rw [he] at hm
  change riesgo C ≤ probabilidad_fusion (duracion C) (.vivo 2 c) at hp
  linarith

def probabilidad_fallos (C j h : ℕ) (z : EstadoEnsayo) : ℝ :=
  fallos paso_ensayo (guardia C) vivo reinicio (duracion C) j h z

theorem fallos_guardados (C j h : ℕ) (z : EstadoEnsayo) :
    probabilidad_fallos C j h z ≤ (1-riesgo C)^j :=
  fallos_cota paso_ensayo (guardia C) vivo reinicio (duracion C)
    (riesgo C) (riesgo_menor_uno C) (fallo_bloque C) j h z

theorem duracion_positiva (C : ℕ) : 1 ≤ duracion C := by
  have ht := tiempo_minimo (C:ℤ)
  have hh := horizonte_posterior (tiempo (C:ℤ))
  unfold duracion
  omega

theorem fallos_evento (C j h : ℕ) (z : EstadoEnsayo) :
    PalabrasGao.media h (fun bs => RepeticionGao.indicador
      (fallos_palabra paso_ensayo (guardia C) vivo reinicio (duracion C) j bs z)) ≤ 
      (1-riesgo C)^j := by
  rw [media_fallos _ _ _ _ _ (duracion_positiva C)]
  exact fallos_guardados C j h z


end GuardiasGao
end
end

-- Adapted from ConteoEnsayos.lean (Said Duran).
section
/- Inclusión determinista: suficientes entradas admisibles fuerzan j bloques
   completos en una palabra sin absorción. Se incluye el extremo terminal. -/

noncomputable section

namespace ConteoEnsayosGao

open RestoGao PalabrasGao RepeticionGao

variable {S : Type}

def cuenta (paso : S → Bool → S) (guardia : S → Bool) : List Bool → S → ℕ
  | [], z => if guardia z then 1 else 0
  | b::bs, z => (if guardia z then 1 else 0)+cuenta paso guardia bs (paso z b)

def todos_vivos (paso : S → Bool → S) (vivo : S → Bool) : List Bool → S → Prop
  | [], z => vivo z=true
  | b::bs, z => vivo z=true ∧ todos_vivos paso vivo bs (paso z b)

theorem cuenta_longitud (paso : S → Bool → S) (guardia : S → Bool) (bs : List Bool) (z : S) :
    cuenta paso guardia bs z ≤ bs.length+1 := by
  induction bs generalizing z with
  | nil => simp [cuenta]; split <;> omega
  | cons b bs ih =>
    have h := ih (paso z b)
    simp only [cuenta,List.length_cons]
    split <;> omega

theorem cuenta_prefijo (paso : S → Bool → S) (guardia : S → Bool)
    (pre post : List Bool) (z : S) :
    cuenta paso guardia (pre++post) z ≤ pre.length+cuenta paso guardia post (recorre paso pre z) := by
  induction pre generalizing z with
  | nil => simp [recorre]
  | cons b pre ih =>
    have h := ih (paso z b)
    simp only [List.cons_append,cuenta,List.length_cons,recorre]
    split <;> omega

theorem cuenta_reinicio (paso : S → Bool → S) (guardia : S → Bool) (reinicio : S → S)
    (hr : ∀ z b, paso (reinicio z) b=paso z b)
    (bs : List Bool) (z : S) :
    cuenta paso guardia bs z ≤ cuenta paso guardia bs (reinicio z)+1 := by
  cases bs with
  | nil => simp only [cuenta]; split <;> split <;> omega
  | cons b bs => simp only [cuenta,hr]; split <;> split <;> omega

theorem vivos_sufijo (paso : S → Bool → S) (vivo : S → Bool)
    (pre post : List Bool) (z : S) (hv : todos_vivos paso vivo (pre++post) z) :
    todos_vivos paso vivo post (recorre paso pre z) := by
  induction pre generalizing z with
  | nil => exact hv
  | cons b pre ih => exact ih (paso z b) hv.2

theorem vivos_cabeza (paso : S → Bool → S) (vivo : S → Bool) (bs : List Bool) (z : S)
    (hv : todos_vivos paso vivo bs z) : vivo z=true := by
  cases bs with
  | nil => exact hv
  | cons b bs => exact hv.1

theorem vivos_reinicio (paso : S → Bool → S) (vivo : S → Bool) (reinicio : S → S)
    (hr : ∀ z b, paso (reinicio z) b=paso z b) (hvr : ∀ z, vivo (reinicio z)=vivo z)
    (bs : List Bool) (z : S) (hv : todos_vivos paso vivo bs z) :
    todos_vivos paso vivo bs (reinicio z) := by
  cases bs with
  | nil => simpa [todos_vivos,hvr] using hv
  | cons b bs => simpa only [todos_vivos,hvr,hr] using hv

theorem completa_bloques (paso : S → Bool → S) (guardia vivo : S → Bool)
    (reinicio : S → S) (W : ℕ) (hW : 1 ≤ W)
    (hr : ∀ z b, paso (reinicio z) b=paso z b) (hvr : ∀ z, vivo (reinicio z)=vivo z)
    (j : ℕ) (bs : List Bool) (z : S)
    (hc : 1+j*(W+2) ≤ cuenta paso guardia bs z) (hv : todos_vivos paso vivo bs z) :
    fallos_palabra paso guardia vivo reinicio W j bs z=true := by
  induction j generalizing bs z with
  | zero => rfl
  | succ j ih =>
    induction bs generalizing z with
    | nil =>
      have hlen := cuenta_longitud paso guardia [] z
      simp only [List.length_nil] at hlen
      nlinarith
    | cons b bs ib =>
      by_cases hg : guardia z=true
      · have hlen := cuenta_longitud paso guardia (b::bs) z
        have hmin : W+3 ≤ 1+(j+1)*(W+2) := by nlinarith
        have hw : W ≤ (b::bs).length := by omega
        let pre := (b::bs).take W
        let post := (b::bs).drop W
        let w := recorre paso pre z
        have hbs : pre++post=b::bs := List.take_append_drop W _
        have hpre : pre.length=W := by
          change ((b::bs).take W).length=W
          rw [List.length_take]
          exact Nat.min_eq_left hw
        have hcp := cuenta_prefijo paso guardia pre post z
        rw [hbs,hpre] at hcp
        have hcr := cuenta_reinicio paso guardia reinicio hr post w
        have hrest : 1+j*(W+2) ≤ cuenta paso guardia post (reinicio w) := by
          change cuenta paso guardia (b::bs) z ≤ W+cuenta paso guardia post w at hcp
          nlinarith
        have hvpost := vivos_sufijo paso vivo pre post z (by simpa [hbs] using hv)
        have hvw : vivo w=true := vivos_cabeza paso vivo post w hvpost
        have hvrest := vivos_reinicio paso vivo reinicio hr hvr post w hvpost
        have hcont := ih post (reinicio w) hrest hvrest
        simp only [fallos_palabra]
        rw [busca_admite paso guardia vivo reinicio W hW _ (b::bs) z hg hw]
        change (vivo w && fallos_palabra paso guardia vivo reinicio W j post (reinicio w))=true
        simp [hvw,hcont]
      · have hcnt : 1+(j+1)*(W+2) ≤ cuenta paso guardia bs (paso z b) := by
          simpa [cuenta,hg] using hc
        have hnext := ib (paso z b) hcnt hv.2
        simpa [fallos_palabra,busca_palabra,hg] using hnext

theorem muerto_recorre (paso : S → Bool → S) (vivo : S → Bool)
    (hm : ∀ z b, vivo z=false → vivo (paso z b)=false)
    (bs : List Bool) (z : S) (hz : vivo z=false) : vivo (recorre paso bs z)=false := by
  induction bs generalizing z with
  | nil => exact hz
  | cons b bs ih => exact ih (paso z b) (hm z b hz)

theorem vivos_terminal (paso : S → Bool → S) (vivo : S → Bool)
    (hm : ∀ z b, vivo z=false → vivo (paso z b)=false)
    (bs : List Bool) (z : S) (hv : vivo (recorre paso bs z)=true) :
    todos_vivos paso vivo bs z := by
  have hz : vivo z=true := by
    cases he : vivo z with
    | true => rfl
    | false =>
      have hf := muerto_recorre paso vivo hm bs z he
      rw [hv] at hf
      contradiction
  induction bs generalizing z with
  | nil => exact hz
  | cons b bs ih =>
    have hchild : vivo (paso z b)=true := by
      cases he : vivo (paso z b) with
      | true => rfl
      | false =>
        have hf := muerto_recorre paso vivo hm bs (paso z b) he
        change vivo (recorre paso bs (paso z b))=true at hv
        rw [hv] at hf
        contradiction
    exact ⟨hz,ih (paso z b) hv hchild⟩

open CadenaCompletaGao GuardiasGao EnsayoGao

def muchas (C j : ℕ) (bs : List Bool) (z : EstadoEnsayo) : Bool :=
  vivo (recorre paso_ensayo bs z) &&
    decide (1+j*(duracion C+2) ≤ cuenta paso_ensayo (guardia C) bs z)

theorem muchas_fallos (C j : ℕ) (bs : List Bool) (z : EstadoEnsayo) (hm : muchas C j bs z=true) :
    fallos_palabra paso_ensayo (guardia C) vivo reinicio (duracion C) j bs z=true := by
  have hv := (Bool.and_eq_true_iff.mp hm).1
  have hc : 1+j*(duracion C+2) ≤ cuenta paso_ensayo (guardia C) bs z := by
    simpa using (Bool.and_eq_true_iff.mp hm).2
  have hmuerto : ∀ z b, vivo z=false → vivo (paso_ensayo z b)=false := by
    intro z b hz
    have he : z.1=.fusion := by simpa [vivo] using hz
    simp [vivo,paso_ensayo,paso,he]
  exact completa_bloques paso_ensayo (guardia C) vivo reinicio (duracion C)
    (duracion_positiva C) (fun _ _ => rfl) (fun _ => rfl) j bs z hc
    (vivos_terminal paso_ensayo vivo hmuerto bs z hv)

theorem cota_muchas (C j h : ℕ) (z : EstadoEnsayo) :
    media h (fun bs => indicador (muchas C j bs z)) ≤ (1-riesgo C)^j := by
  have hp : ∀ bs, indicador (muchas C j bs z)  ≤  indicador
      (fallos_palabra paso_ensayo (guardia C) vivo reinicio (duracion C) j bs z) := by
    intro bs
    by_cases hm : muchas C j bs z=true
    · simp [indicador,hm,muchas_fallos C j bs z hm]
    · simp [indicador,hm]
      split <;> norm_num
  exact (media_mono h _ _ (fun bs _ => hp bs)).trans (fallos_evento C j h z)

def probabilidad_pocas (C j h : ℕ) (z : EstadoEnsayo) : ℝ :=
  media h (fun bs => indicador (vivo (recorre paso_ensayo bs z) && decide
    (cuenta paso_ensayo (guardia C) bs z<1+j*(duracion C+2))))

theorem supervivencia_por_entradas (C j h : ℕ) (z : EstadoEnsayo) :
    1-probabilidad_fusion h z.1 ≤ probabilidad_pocas C j h z+(1-riesgo C)^j := by
  have hp : ∀ bs, indicador (vivo (recorre paso_ensayo bs z)) ≤ 
      indicador (vivo (recorre paso_ensayo bs z) && decide
        (cuenta paso_ensayo (guardia C) bs z<1+j*(duracion C+2)))+
      indicador (muchas C j bs z) := by
    intro bs
    by_cases hc : cuenta paso_ensayo (guardia C) bs z<1+j*(duracion C+2)
    · cases hv : vivo (recorre paso_ensayo bs z) <;> simp [indicador,muchas,hv,hc,show ¬1+j*(duracion C+2) ≤ cuenta paso_ensayo (guardia C) bs z by omega]
    · have hg : 1+j*(duracion C+2) ≤ cuenta paso_ensayo (guardia C) bs z := by omega
      simp [indicador,muchas,hc,hg]
  have hm := media_mono h _ _ (fun bs _ => hp bs)
  rw [media_suma,media_recorre paso_ensayo (fun w => indicador (vivo w)) h z] at hm
  have hcomp := complemento h z
  have hmany := cota_muchas C j h z
  change _ ≤ probabilidad_pocas C j h z+_ at hm
  linarith


end ConteoEnsayosGao
end
end

-- Adapted from Lagartijas.lean (Said Duran).
section
/- Lagartijas: pocas entradas admisibles en h pasos vivos es improbable.
   Un potencial por huecos entre entradas guardadas: cada hueco empieza en una
   entrada, recorre la excursión (cola H3) y la frontera (potencial geométrico).
   Todo sobre la cadena original y palabras de bits justos; sin condicionar. -/

noncomputable section
open Classical

namespace LagartijasGao

open CadenaCompletaGao MomentosGao RestoGao PalabrasGao GuardiasGao

/-! ## Riesgo de un hueco -/

section Hueco

variable (C : ℕ) (U : ℝ)

/-- Estado de ensayo y marca de magnitud acotada por U hasta ahora. -/
abbrev EstadoHueco := EstadoEnsayo × Bool

def paso_hueco (s : EstadoHueco) (b : Bool) : EstadoHueco :=
  (paso_ensayo s.1 b, s.2 && decide (tamano (paso_ensayo s.1 b).1  ≤  U))

def activo (s : EstadoHueco) : Bool := GuardiasGao.vivo s.1 && s.2

def rama (f : EstadoHueco → ℝ) (s : EstadoHueco) (b : Bool) : ℝ :=
  if guardia C (paso_hueco U s b).1 then 0 else f (paso_hueco U s b)

/-- Probabilidad de seguir n pasos más, vivo y acotado, sin nueva entrada guardada. -/
def riesgo_hueco : ℕ → EstadoHueco → ℝ
  | 0, s => if activo s then 1 else 0
  | n+1, s => if activo s then
      (rama C U (riesgo_hueco n) s false+rama C U (riesgo_hueco n) s true)/2 else 0

theorem riesgo_inactivo (n : ℕ) (s : EstadoHueco) (hs : activo s=false) :
    riesgo_hueco C U n s=0 := by
  cases n <;> simp [riesgo_hueco,hs]

theorem riesgo_cotas (n : ℕ) (s : EstadoHueco) :
    0 ≤ riesgo_hueco C U n s ∧ riesgo_hueco C U n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [riesgo_hueco]; split <;> norm_num
  | succ n ih =>
    have hr : ∀ b, 0 ≤ rama C U (riesgo_hueco C U n) s b ∧ rama C U (riesgo_hueco C U n) s b ≤ 1 := by
      intro b
      unfold rama
      split
      · norm_num
      · exact ih _
    have h0 := hr false
    have h1 := hr true
    simp only [riesgo_hueco]
    split
    · constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]
    · norm_num

theorem riesgo_no_negativo (n : ℕ) (s : EstadoHueco) : 0 ≤ riesgo_hueco C U n s :=
  (riesgo_cotas C U n s).1

theorem riesgo_uno (n : ℕ) (s : EstadoHueco) : riesgo_hueco C U n s ≤ 1 :=
  (riesgo_cotas C U n s).2

theorem riesgo_antitono_paso (n : ℕ) (s : EstadoHueco) :
    riesgo_hueco C U (n+1) s ≤ riesgo_hueco C U n s := by
  induction n generalizing s with
  | zero =>
    have h := riesgo_uno C U 1 s
    by_cases hs : activo s=true
    · simp only [riesgo_hueco,hs,if_true] at h ⊢
      simpa [riesgo_hueco,hs] using h
    · have hf : activo s=false := by simpa using hs
      simp [riesgo_inactivo C U _ s hf]
  | succ n ih =>
    have hr : ∀ b, rama C U (riesgo_hueco C U (n+1)) s b ≤ rama C U (riesgo_hueco C U n) s b := by
      intro b
      unfold rama
      split
      · rfl
      · exact ih _
    have h0 := hr false
    have h1 := hr true
    conv_lhs => rw [riesgo_hueco]
    conv_rhs => rw [riesgo_hueco]
    split
    · linarith
    · rfl

theorem riesgo_antitono (n k : ℕ) (s : EstadoHueco) :
    riesgo_hueco C U (n+k) s ≤ riesgo_hueco C U n s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact (riesgo_antitono_paso C U (n+k) s).trans ih

theorem activo_hijo (s : EstadoHueco) (b : Bool) (h : activo (paso_hueco U s b)=true) :
    activo s=true := by
  have hv : GuardiasGao.vivo (paso_ensayo s.1 b)=true ∧
      (s.2 && decide (tamano (paso_ensayo s.1 b).1 ≤ U))=true := by
    simpa [activo,paso_hueco] using h
  have hok : s.2=true := (Bool.and_eq_true_iff.mp hv.2).1
  have hvivo : GuardiasGao.vivo s.1=true := by
    by_contra hz
    have hf : s.1.1=.fusion := by simpa [GuardiasGao.vivo] using hz
    have hp : (paso_ensayo s.1 b).1=.fusion := by simp [paso_ensayo,hf,paso]
    have hv1 := hv.1
    simp [GuardiasGao.vivo,hp] at hv1
  simp [activo,hvivo,hok]

end Hueco

/-! ## Autómata aumentado y potencial global -/

section Global

variable (C : ℕ) (U : ℝ)

structure Aumentado where
  z : EstadoEnsayo
  i : ℕ
  a : ℕ
  ok : Bool

def paso_aumentado (σ : Aumentado) (b : Bool) : Aumentado :=
  if guardia C (paso_hueco U (σ.z,σ.ok) b).1 then
    ⟨(paso_hueco U (σ.z,σ.ok) b).1,σ.i+1,0,(paso_hueco U (σ.z,σ.ok) b).2⟩
  else ⟨(paso_hueco U (σ.z,σ.ok) b).1,σ.i,σ.a+1,(paso_hueco U (σ.z,σ.ok) b).2⟩

theorem aumentado_hueco (σ : Aumentado) (b : Bool) :
    ((paso_aumentado C U σ b).z,(paso_aumentado C U σ b).ok)=paso_hueco U (σ.z,σ.ok) b := by
  unfold paso_aumentado
  split <;> rfl

theorem aumentado_indice (σ : Aumentado) (b : Bool) :
    σ.i ≤ (paso_aumentado C U σ b).i := by
  unfold paso_aumentado
  split <;> simp

/-- Hueco demasiado largo: vivo, acotado, menos de N entradas y edad al menos G. -/
def objetivo (N G : ℕ) (σ : Aumentado) : ℝ :=
  if activo (σ.z,σ.ok)=true ∧ σ.i<N ∧ G ≤ σ.a then 1 else 0

def potencial (N G : ℕ) (q : ℝ) (σ : Aumentado) : ℝ :=
  if activo (σ.z,σ.ok)=true ∧ σ.i<N then
    ((N-1-σ.i:ℕ):ℝ)*q+riesgo_hueco C U (G-σ.a) (σ.z,σ.ok) else 0

theorem potencial_no_negativo (N G : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (σ : Aumentado) :
    0 ≤ potencial C U N G q σ := by
  unfold potencial
  split
  · have := riesgo_no_negativo C U (G-σ.a) (σ.z,σ.ok)
    positivity
  · rfl

theorem objetivo_dominado (N G : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (σ : Aumentado) :
    MaximosGao.indicador (objetivo N G) (1/2) σ ≤ potencial C U N G q σ := by
  have hpot := potencial_no_negativo C U N G q hq0 σ
  unfold MaximosGao.indicador objetivo
  by_cases ht : activo (σ.z,σ.ok)=true ∧ σ.i<N ∧ G ≤ σ.a
  · have hr : riesgo_hueco C U (G-σ.a) (σ.z,σ.ok)=1 := by
      rw [show G-σ.a=0 by omega]
      simp [riesgo_hueco,ht.1]
    have hp : potencial C U N G q σ=((N-1-σ.i:ℕ):ℝ)*q+1 := by
      simp [potencial,ht.1,ht.2.1,hr]
    have hA : 0 ≤ ((N-1-σ.i:ℕ):ℝ)*q := by positivity
    rw [if_pos ht,if_pos (by norm_num : (1:ℝ)/2<1),hp]
    linarith
  · rw [if_neg ht,if_neg (by norm_num : ¬(1:ℝ)/2<0)]
    exact hpot

/-- Cada hijo del potencial queda bajo la rama del riesgo correspondiente. -/
theorem potencial_hijo (N G : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ s : EstadoHueco, activo s=true → guardia C s.1=true → riesgo_hueco C U G s ≤ q)
    (σ : Aumentado) (b : Bool) :
    potencial C U N G q (paso_aumentado C U σ b) ≤ 
      ((N-1-σ.i:ℕ):ℝ)*q+rama C U (riesgo_hueco C U (G-σ.a-1)) (σ.z,σ.ok) b := by
  have hA : 0 ≤ ((N-1-σ.i:ℕ):ℝ)*q := by positivity
  by_cases hg : guardia C (paso_hueco U (σ.z,σ.ok) b).1=true
  · have he : paso_aumentado C U σ b=
        ⟨(paso_hueco U (σ.z,σ.ok) b).1,σ.i+1,0,(paso_hueco U (σ.z,σ.ok) b).2⟩ := by
      simp [paso_aumentado,hg]
    have hrama : rama C U (riesgo_hueco C U (G-σ.a-1)) (σ.z,σ.ok) b=0 := by
      simp [rama,hg]
    rw [he,hrama]
    unfold potencial
    dsimp only
    split_ifs with hc
    · have hG := hq (paso_hueco U (σ.z,σ.ok) b) (by simpa using hc.1) hg
      have hnat : (N-1-(σ.i+1):ℕ)+1=N-1-σ.i := by omega
      have hcast : ((N-1-(σ.i+1):ℕ):ℝ)+1=((N-1-σ.i:ℕ):ℝ) := by exact_mod_cast hnat
      rw [← hcast,Nat.sub_zero]
      have hq' : riesgo_hueco C U G ((paso_hueco U (σ.z,σ.ok) b).1,
          (paso_hueco U (σ.z,σ.ok) b).2) ≤ q := by simpa using hG
      nlinarith
    · linarith
  · have hgf : guardia C (paso_hueco U (σ.z,σ.ok) b).1=false := by simpa using hg
    have he : paso_aumentado C U σ b=
        ⟨(paso_hueco U (σ.z,σ.ok) b).1,σ.i,σ.a+1,(paso_hueco U (σ.z,σ.ok) b).2⟩ := by
      simp [paso_aumentado,hgf]
    have hrama : rama C U (riesgo_hueco C U (G-σ.a-1)) (σ.z,σ.ok) b=
        riesgo_hueco C U (G-σ.a-1) (paso_hueco U (σ.z,σ.ok) b) := by
      simp [rama,hgf]
    rw [he,hrama]
    have hR := riesgo_no_negativo C U (G-σ.a-1) (paso_hueco U (σ.z,σ.ok) b)
    unfold potencial
    dsimp only
    split_ifs with hc
    · rw [show G-(σ.a+1)=G-σ.a-1 by omega]
    · linarith

theorem potencial_superarmonico (N G : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ s : EstadoHueco, activo s=true → guardia C s.1=true → riesgo_hueco C U G s ≤ q)
    (σ : Aumentado) :
    (potencial C U N G q (paso_aumentado C U σ false)+
      potencial C U N G q (paso_aumentado C U σ true))/2 ≤ potencial C U N G q σ := by
  by_cases hσ : activo (σ.z,σ.ok)=true ∧ σ.i<N
  · have h0 := potencial_hijo C U N G q hq0 hq σ false
    have h1 := potencial_hijo C U N G q hq0 hq σ true
    have hp : potencial C U N G q σ=((N-1-σ.i:ℕ):ℝ)*q+riesgo_hueco C U (G-σ.a) (σ.z,σ.ok) := by
      simp [potencial,hσ.1,hσ.2]
    rw [hp]
    by_cases ha : G ≤ σ.a
    · have hr1 : riesgo_hueco C U (G-σ.a) (σ.z,σ.ok)=1 := by
        rw [show G-σ.a=0 by omega]
        simp [riesgo_hueco,hσ.1]
      have hb : ∀ b, rama C U (riesgo_hueco C U (G-σ.a-1)) (σ.z,σ.ok) b ≤ 1 := by
        intro b
        unfold rama
        split
        · norm_num
        · exact riesgo_uno C U _ _
      have hb0 := hb false
      have hb1 := hb true
      rw [hr1]
      linarith
    · have hr : riesgo_hueco C U (G-σ.a) (σ.z,σ.ok)=
          (rama C U (riesgo_hueco C U (G-σ.a-1)) (σ.z,σ.ok) false+
            rama C U (riesgo_hueco C U (G-σ.a-1)) (σ.z,σ.ok) true)/2 := by
        rw [show G-σ.a=(G-σ.a-1)+1 by omega]
        simp [riesgo_hueco,hσ.1]
      rw [hr]
      linarith
  · have hp : potencial C U N G q σ=0 := by simp [potencial,hσ]
    have hc : ∀ b, potencial C U N G q (paso_aumentado C U σ b)=0 := by
      intro b
      unfold potencial
      split
      · rename_i hc
        exfalso
        apply hσ
        have hh := aumentado_hueco C U σ b
        have ha : activo (σ.z,σ.ok)=true := by
          apply activo_hijo U (σ.z,σ.ok) b
          rw [← hh]
          exact hc.1
        exact ⟨ha,lt_of_le_of_lt (aumentado_indice C U σ b) hc.2⟩
      · rfl
    rw [hp,hc false,hc true]
    norm_num

theorem objetivo_cruce (N G : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ s : EstadoHueco, activo s=true → guardia C s.1=true → riesgo_hueco C U G s ≤ q)
    (n : ℕ) (σ : Aumentado) :
    MaximosGao.cruce (paso_aumentado C U) (objetivo N G) (1/2) n σ ≤ potencial C U N G q σ :=
  MaximosGao.cruce_dominado _ _ _ _ (objetivo_dominado C U N G q hq0)
    (potencial_superarmonico C U N G q hq0 hq) n σ

end Global

/-! ## Reloj determinista: sin hueco largo hay N entradas antes de h -/

section Reloj

variable (C : ℕ) (U : ℝ)

theorem aumentado_z (σ : Aumentado) (b : Bool) :
    (paso_aumentado C U σ b).z=paso_ensayo σ.z b := by
  unfold paso_aumentado
  split <;> rfl

theorem aumentado_ok (σ : Aumentado) (b : Bool) :
    (paso_aumentado C U σ b).ok=(σ.ok && decide (tamano (paso ((σ.z).1) b) ≤ U)) := by
  unfold paso_aumentado
  split <;> rfl

theorem aumentado_reinicio (σ : Aumentado) (b : Bool) (hg : guardia C (paso_ensayo σ.z b)=true) :
    (paso_aumentado C U σ b).i=σ.i+1 ∧ (paso_aumentado C U σ b).a=0 := by
  have hg2 : guardia C (paso_hueco U (σ.z,σ.ok) b).1=true := by simpa [paso_hueco] using hg
  simp [paso_aumentado,hg2]

theorem aumentado_sigue (σ : Aumentado) (b : Bool) (hg : guardia C (paso_ensayo σ.z b)=false) :
    (paso_aumentado C U σ b).i=σ.i ∧ (paso_aumentado C U σ b).a=σ.a+1 := by
  have hg2 : guardia C (paso_hueco U (σ.z,σ.ok) b).1=false := by simpa [paso_hueco] using hg
  simp [paso_aumentado,hg2]

theorem vivo_hijo_ensayo (z : EstadoEnsayo) (b : Bool)
    (h : GuardiasGao.vivo (paso_ensayo z b)=true) : GuardiasGao.vivo z=true := by
  by_contra hz
  have hf : z.1=.fusion := by simpa [GuardiasGao.vivo] using hz
  have hp : (paso_ensayo z b).1=.fusion := by simp [paso_ensayo,hf,paso]
  simp [GuardiasGao.vivo,hp] at h

theorem vivo_recorre_inicio (bs : List Bool) (z : EstadoEnsayo)
    (h : GuardiasGao.vivo (recorre paso_ensayo bs z)=true) : GuardiasGao.vivo z=true := by
  induction bs generalizing z with
  | nil => exact h
  | cons b bs ih => exact vivo_hijo_ensayo z b (ih (paso_ensayo z b) h)

theorem recorre_aumentado_z (bs : List Bool) (σ : Aumentado) :
    (recorre (paso_aumentado C U) bs σ).z=recorre paso_ensayo bs σ.z := by
  induction bs generalizing σ with
  | nil => rfl
  | cons b bs ih =>
    simp only [recorre]
    rw [ih,aumentado_z]

theorem cuenta_aumentado (bs : List Bool) (σ : Aumentado) :
    ConteoEnsayosGao.cuenta paso_ensayo (guardia C) bs σ.z+σ.i=
      (recorre (paso_aumentado C U) bs σ).i+(if guardia C σ.z then 1 else 0) := by
  induction bs generalizing σ with
  | nil => simp only [ConteoEnsayosGao.cuenta,recorre]; omega
  | cons b bs ih =>
    have hi := ih (paso_aumentado C U σ b)
    rw [aumentado_z] at hi
    simp only [ConteoEnsayosGao.cuenta,recorre]
    by_cases hg : guardia C (paso_ensayo σ.z b)=true
    · have hr := (aumentado_reinicio C U σ b hg).1
      rw [hr] at hi
      simp only [hg,if_true] at hi
      omega
    · have hgf : guardia C (paso_ensayo σ.z b)=false := by simpa using hg
      have hr := (aumentado_sigue C U σ b hgf).1
      rw [hr] at hi
      simp only [hgf,Bool.false_eq_true,if_false] at hi
      omega

theorem cruza_cabeza {S : Type} (p : S → Bool → S) (u : S → ℝ) (V : ℝ) (bs : List Bool) (z : S)
    (h : ¬cruza p u V bs z) : u z ≤ V := cruza_prefijo p u V [] bs z h

theorem reloj_determinista (N G : ℕ) : ∀ (bs : List Bool) (σ : Aumentado) (t : ℕ),
    σ.ok=true → (N ≤ σ.i ∨ t ≤ σ.i*G+σ.a) →
    ¬cruza paso tamano U bs σ.z.1 →
    ¬cruza (paso_aumentado C U) (objetivo N G) (1/2) bs σ →
    GuardiasGao.vivo (recorre paso_ensayo bs σ.z)=true →
    N ≤ (recorre (paso_aumentado C U) bs σ).i ∨
      (t+bs.length ≤ (recorre (paso_aumentado C U) bs σ).i*G+(recorre (paso_aumentado C U) bs σ).a ∧
        (recorre (paso_aumentado C U) bs σ).a<G) := by
  intro bs
  induction bs with
  | nil =>
    intro σ t hok hinv _ hobj hv
    simp only [recorre,List.length_nil,Nat.add_zero]
    have hv0 : GuardiasGao.vivo σ.z=true := by simpa [recorre] using hv
    have hact : activo (σ.z,σ.ok)=true := by simp [activo,hok,hv0]
    have hno : ¬(activo (σ.z,σ.ok)=true ∧ σ.i<N ∧ G ≤ σ.a) := by
      intro ht
      apply hobj
      simp only [cruza,objetivo]
      rw [if_pos ht]
      norm_num
    by_cases hN : N ≤ σ.i
    · exact Or.inl hN
    · right
      rcases hinv with h | h
      · exact absurd h hN
      · refine ⟨h,?_⟩
        by_contra ha
        exact hno ⟨hact,by omega,by omega⟩
  | cons b bs ih =>
    intro σ t hok hinv htam hobj hv
    simp only [cruza,not_or] at htam hobj
    have hv0 : GuardiasGao.vivo σ.z=true := vivo_recorre_inicio (b::bs) σ.z hv
    have hact : activo (σ.z,σ.ok)=true := by simp [activo,hok,hv0]
    have hno : ¬(activo (σ.z,σ.ok)=true ∧ σ.i<N ∧ G ≤ σ.a) := by
      intro ht
      apply hobj.1
      simp only [objetivo]
      rw [if_pos ht]
      norm_num
    have hok2 : (paso_aumentado C U σ b).ok=true := by
      rw [aumentado_ok]
      have ht := cruza_cabeza paso tamano U bs (paso σ.z.1 b) htam.2
      simp [hok,ht]
    have hinv2 : N ≤ (paso_aumentado C U σ b).i ∨
        t+1 ≤ (paso_aumentado C U σ b).i*G+(paso_aumentado C U σ b).a := by
      by_cases hN : N ≤ σ.i
      · exact Or.inl (hN.trans (aumentado_indice C U σ b))
      · right
        have hti : t ≤ σ.i*G+σ.a := by
          rcases hinv with h | h
          · exact absurd h hN
          · exact h
        have haG : σ.a<G := by
          by_contra ha
          exact hno ⟨hact,by omega,by omega⟩
        by_cases hg : guardia C (paso_ensayo σ.z b)=true
        · obtain ⟨hi,ha⟩ := aumentado_reinicio C U σ b hg
          rw [hi,ha,Nat.succ_mul]
          omega
        · have hgf : guardia C (paso_ensayo σ.z b)=false := by simpa using hg
          obtain ⟨hi,ha⟩ := aumentado_sigue C U σ b hgf
          rw [hi,ha]
          omega
    have hz : (paso_aumentado C U σ b).z=paso_ensayo σ.z b := aumentado_z C U σ b
    have htam2 : ¬cruza paso tamano U bs (paso_aumentado C U σ b).z.1 := by
      rw [hz]
      exact htam.2
    have hv2 : GuardiasGao.vivo (recorre paso_ensayo bs (paso_aumentado C U σ b).z)=true := by
      rw [hz]
      exact hv
    have hr := ih (paso_aumentado C U σ b) (t+1) hok2 hinv2 htam2 hobj.2 hv2
    simp only [recorre,List.length_cons]
    rcases hr with h | h
    · exact Or.inl h
    · right
      exact ⟨by omega,h.2⟩

/-- Estado inicial de la cadena de ensayos y del autómata aumentado. -/
def inicio_ensayo : EstadoEnsayo := (.vivo 0 1,false)

def inicio_aumentado : Aumentado := ⟨inicio_ensayo,0,0,true⟩

theorem muchas_entradas (N G h : ℕ) (hNG : N*G ≤ h) (bs : List Bool) (hb : bs.length=h)
    (h1 : ¬cruza paso tamano U bs (.vivo 0 1))
    (h2 : ¬cruza (paso_aumentado C U) (objetivo N G) (1/2) bs inicio_aumentado)
    (hv : GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo)=true) :
    N ≤ ConteoEnsayosGao.cuenta paso_ensayo (guardia C) bs inicio_ensayo := by
  have hr := reloj_determinista C U N G bs inicio_aumentado 0 rfl
    (Or.inr (by simp [inicio_aumentado])) h1 h2 hv
  have hc := cuenta_aumentado C U bs inicio_aumentado
  have hg : guardia C inicio_ensayo=false := by simp [guardia,inicio_ensayo]
  have hc2 : ConteoEnsayosGao.cuenta paso_ensayo (guardia C) bs inicio_ensayo=
      (recorre (paso_aumentado C U) bs inicio_aumentado).i := by
    have hz : inicio_aumentado.z=inicio_ensayo := rfl
    have hi : inicio_aumentado.i=0 := rfl
    rw [hz,hi,hg] at hc
    simpa using hc
  rw [hc2]
  rcases hr with h | h
  · exact h
  · by_contra hlt
    have hle : (recorre (paso_aumentado C U) bs inicio_aumentado).i+1 ≤ N := by omega
    have hm := Nat.mul_le_mul_right G hle
    rw [Nat.succ_mul] at hm
    rw [hb] at h
    omega

/-- alcanza y el cruce genérico son la misma recursión. -/
theorem alcanza_cruce (V : ℝ) (n : ℕ) (z : Estado) :
    alcanza V n z=MaximosGao.cruce paso tamano V n z := by
  induction n generalizing z with
  | zero => simp [alcanza,MaximosGao.cruce,MomentosGao.indicador,MaximosGao.indicador]
  | succ n ih => simp only [alcanza,MaximosGao.cruce,ih]

theorem pocas_entradas (N G h : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ s : EstadoHueco, activo s=true → guardia C s.1=true → riesgo_hueco C U G s ≤ q)
    (hNG : N*G ≤ h) :
    media h (fun bs => RepeticionGao.indicador (GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo) &&
      decide (ConteoEnsayosGao.cuenta paso_ensayo (guardia C) bs inicio_ensayo<N))) ≤ 
      alcanza U h (.vivo 0 1)+potencial C U N G q inicio_aumentado := by
  have hpt : ∀ bs : List Bool, bs.length=h →
      RepeticionGao.indicador (GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo) &&
        decide (ConteoEnsayosGao.cuenta paso_ensayo (guardia C) bs inicio_ensayo<N)) ≤ 
      marca (cruza paso tamano U bs (.vivo 0 1))+
        marca (cruza (paso_aumentado C U) (objetivo N G) (1/2) bs inicio_aumentado) := by
    intro bs hb
    have hm1 : 0 ≤ marca (cruza paso tamano U bs (.vivo 0 1)) := by unfold marca; split <;> norm_num
    have hm2 : 0 ≤ marca (cruza (paso_aumentado C U) (objetivo N G) (1/2) bs inicio_aumentado) := by
      unfold marca; split <;> norm_num
    by_cases hA : (GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo) &&
        decide (ConteoEnsayosGao.cuenta paso_ensayo (guardia C) bs inicio_ensayo<N))=true
    · have hv := (Bool.and_eq_true_iff.mp hA).1
      have hlt : ConteoEnsayosGao.cuenta paso_ensayo (guardia C) bs inicio_ensayo<N := by
        simpa using (Bool.and_eq_true_iff.mp hA).2
      rw [hA]
      by_cases c1 : cruza paso tamano U bs (.vivo 0 1)
      · have e1 : marca (cruza paso tamano U bs (.vivo 0 1))=1 := by simp [marca,c1]
        simp only [RepeticionGao.indicador,if_true]; linarith
      · by_cases c2 : cruza (paso_aumentado C U) (objetivo N G) (1/2) bs inicio_aumentado
        · have e2 : marca (cruza (paso_aumentado C U) (objetivo N G) (1/2) bs inicio_aumentado)=1 := by
            unfold marca; rw [if_pos c2]
          simp only [RepeticionGao.indicador,if_true]; linarith
        · exfalso
          have := muchas_entradas C U N G h hNG bs hb c1 c2 hv
          omega
    · have hf : (GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo) &&
          decide (ConteoEnsayosGao.cuenta paso_ensayo (guardia C) bs inicio_ensayo<N))=false := by
        simpa using hA
      rw [hf]
      simp only [RepeticionGao.indicador,Bool.false_eq_true,if_false]
      linarith
  have hm := media_mono h _ _ hpt
  rw [media_suma,media_cruza,media_cruza] at hm
  rw [alcanza_cruce]
  have hc := objetivo_cruce C U N G q hq0 hq h inicio_aumentado
  linarith

end Reloj

/-! ## Un hueco que empieza en una entrada: excursión y frontera -/

section Excursion

variable (C : ℕ) (U : ℝ)

/-- P_z(la excursión sigue en el RestoGao.interior tras k pasos), con la cadena detenida. -/
def surv (k : ℕ) (z : Estado) : ℝ :=
  promedio SupervivenciaGao.paso_excursion SupervivenciaGao.vivo k z

theorem surv_fuera (k : ℕ) (z : Estado) (hz : RestoGao.interior z=false) : surv k z=0 := by
  induction k with
  | zero => simp [surv,promedio,SupervivenciaGao.vivo,hz]
  | succ k ih =>
    unfold surv at ih ⊢
    simp only [promedio,SupervivenciaGao.paso_excursion,hz,Bool.false_eq_true,if_false,ih]
    norm_num

theorem surv_paso (k : ℕ) (z : Estado) (hz : RestoGao.interior z=true) :
    surv (k+1) z=(surv k (paso z false)+surv k (paso z true))/2 := by
  simp [surv,promedio,SupervivenciaGao.paso_excursion,hz]

theorem surv_cotas (k : ℕ) (z : Estado) : 0 ≤ surv k z ∧ surv k z ≤ 1 := by
  have hv0 : ∀ w, 0 ≤ SupervivenciaGao.vivo w := SupervivenciaGao.vivo_no_negativo
  have hv1 : ∀ w, SupervivenciaGao.vivo w ≤ 1 := by
    intro w; unfold SupervivenciaGao.vivo; split <;> norm_num
  constructor
  · exact promedio_no_negativo _ _ hv0 k z
  · have h := promedio_mono SupervivenciaGao.paso_excursion _ (fun _ => 1) hv1 k z
    rwa [promedio_constante] at h

theorem surv_cero (z : Estado) (hz : RestoGao.interior z=true) : surv 0 z=1 := by
  simp [surv,promedio,SupervivenciaGao.vivo,hz]

/-- Desde el RestoGao.interior se sigue en el RestoGao.interior o se sale exactamente a k=1. -/
theorem interior_hijo (z : Estado) (hz : RestoGao.interior z=true) (b : Bool) :
    RestoGao.interior (paso z b)=true ∨ ∃ c, paso z b=.vivo 1 c := by
  cases z with
  | fusion => simp [RestoGao.interior] at hz
  | vivo k c =>
    cases k with
    | zero => simp [RestoGao.interior] at hz
    | succ k =>
      cases k with
      | zero => simp [RestoGao.interior] at hz
      | succ k =>
        by_cases hc : c%2=0
        · left; cases b <;> simp [paso,hc,RestoGao.interior]
        · cases b with
          | false => left; simp [paso,hc,RestoGao.interior]
          | true =>
            cases k with
            | zero => right; exact ⟨(c-coef 1)/2,by simp [paso,hc]⟩
            | succ j => left; simp [paso,hc,RestoGao.interior]

theorem entrada_desde_interior (z w : Estado) (hz : RestoGao.interior z=true) : entrada z w=false := by
  cases z with
  | fusion => simp [RestoGao.interior] at hz
  | vivo k c =>
    cases k with
    | zero => simp [RestoGao.interior] at hz
    | succ k =>
      cases k with
      | zero => simp [RestoGao.interior] at hz
      | succ k => cases w <;> simp [entrada]

theorem guardia_desde_interior (s : EstadoHueco) (hz : RestoGao.interior s.1.1=true) (b : Bool) :
    guardia C (paso_hueco U s b).1=false := by
  simp [paso_hueco,paso_ensayo,guardia,entrada_desde_interior _ _ hz]

def cota_excursion (β : ℝ) (B n : ℕ) (s : EstadoHueco) : ℝ :=
  if activo s=true then
    (if RestoGao.interior s.1.1=true then (if B+1 ≤ n then surv (n-(B+1)) s.1.1+β else 1+β)
     else riesgo_hueco C U n s)
  else 0

theorem riesgo_excursion (β : ℝ) (B : ℕ) (hβ0 : 0 ≤ β)
    (hβ : ∀ (n : ℕ) (s : EstadoHueco) (c : ℤ), B ≤ n → activo s=true → s.1.1=.vivo 1 c →
      riesgo_hueco C U n s ≤ β) :
    ∀ (n : ℕ) (s : EstadoHueco), riesgo_hueco C U n s ≤ cota_excursion C U β B n s := by
  intro n
  induction n with
  | zero =>
    intro s
    unfold cota_excursion
    by_cases ha : activo s=true
    · by_cases hi : RestoGao.interior s.1.1=true
      · simp only [ha,hi,if_true,show ¬(B+1 ≤ 0) by omega,if_false]
        have := riesgo_uno C U 0 s
        linarith
      · simp [ha,hi]
    · have hf : activo s=false := by simpa using ha
      simp [hf,riesgo_inactivo C U 0 s hf]
  | succ n ih =>
    intro s
    by_cases ha : activo s=true
    · by_cases hi : RestoGao.interior s.1.1=true
      · by_cases hB : B+1 ≤ n
        · have hcota : cota_excursion C U β B (n+1) s=
              (surv (n-(B+1)) (paso s.1.1 false)+surv (n-(B+1)) (paso s.1.1 true))/2+β := by
            unfold cota_excursion
            rw [if_pos ha,if_pos hi,if_pos (by omega),show n+1-(B+1)=(n-(B+1))+1 by omega,
              surv_paso _ _ hi]
          have hrama : ∀ b, rama C U (riesgo_hueco C U n) s b ≤ surv (n-(B+1)) (paso s.1.1 b)+β := by
            intro b
            have hg := guardia_desde_interior C U s hi b
            have hw1 : (paso_hueco U s b).1.1=paso s.1.1 b := rfl
            simp only [rama,hg,Bool.false_eq_true,if_false]
            have hc := ih (paso_hueco U s b)
            have hs0 := (surv_cotas (n-(B+1)) (paso s.1.1 b)).1
            unfold cota_excursion at hc
            by_cases hab : activo (paso_hueco U s b)=true
            · rw [if_pos hab] at hc
              by_cases hib : RestoGao.interior (paso_hueco U s b).1.1=true
              · rw [if_pos hib,if_pos hB,hw1] at hc
                exact hc
              · rw [if_neg hib] at hc
                have hib2 : RestoGao.interior (paso s.1.1 b)=false := by simpa [hw1] using hib
                rcases interior_hijo s.1.1 hi b with h | ⟨c,hc1⟩
                · rw [h] at hib2; exact absurd hib2 (by simp)
                · have hβn := hβ n (paso_hueco U s b) c (by omega) hab (by rw [hw1,hc1])
                  rw [surv_fuera _ _ hib2]
                  linarith
            · rw [if_neg hab] at hc
              linarith
          have h0 := hrama false
          have h1 := hrama true
          rw [hcota]
          simp only [riesgo_hueco,ha,if_true]
          linarith
        · have hge : 1 ≤ cota_excursion C U β B (n+1) s := by
            unfold cota_excursion
            rw [if_pos ha,if_pos hi]
            split
            · rw [show n+1-(B+1)=0 by omega,surv_cero _ hi]
              linarith
            · linarith
          have := riesgo_uno C U (n+1) s
          linarith
      · have hf : RestoGao.interior s.1.1=false := by simpa using hi
        unfold cota_excursion
        simp [ha,hf]
    · have hf : activo s=false := by simpa using ha
      unfold cota_excursion
      simp [hf,riesgo_inactivo C U (n+1) s hf]

/-- Riesgo de un hueco desde una entrada: cola de la excursión más frontera. -/
theorem riesgo_entrada (β : ℝ) (B d : ℕ) (hβ0 : 0 ≤ β)
    (hβ : ∀ (n : ℕ) (s : EstadoHueco) (c : ℤ), B ≤ n → activo s=true → s.1.1=.vivo 1 c →
      riesgo_hueco C U n s ≤ β)
    (c : ℤ) (bandera : Bool) :
    riesgo_hueco C U (d+B+1) ((.vivo 2 c,bandera),true) ≤ SupervivenciaGao.supervivencia d c+β := by
  have h := riesgo_excursion C U β B hβ0 hβ (d+B+1) ((.vivo 2 c,bandera),true)
  have ha : activo ((.vivo 2 c,bandera),true)=true := by simp [activo,GuardiasGao.vivo]
  have hi : RestoGao.interior (Estado.vivo 2 c)=true := rfl
  unfold cota_excursion at h
  rw [if_pos ha,if_pos hi,if_pos (by omega),show d+B+1-(B+1)=d by omega] at h
  exact h

end Excursion

/-! ## Frontera: potencial geométrico con la valoración diádica del hueco -/

section Frontera

variable (C : ℕ) (U : ℝ)

def dos_adica (c : ℤ) : ℕ := padicValNat 2 c.natAbs

theorem dos_adica_impar (c : ℤ) (hc : c%2 ≠ 0) : dos_adica c=0 := by
  unfold dos_adica
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  have h2 : (2:ℤ) ∣ c := Int.natAbs_dvd_natAbs.mp (by simpa using h)
  omega

theorem dos_adica_doble (e : ℤ) (he : e ≠ 0) : dos_adica (2*e)=dos_adica e+1 := by
  unfold dos_adica
  rw [Int.natAbs_mul]
  have h2 : (2:ℤ).natAbs=2 := rfl
  rw [h2,padicValNat.mul (by norm_num) (Int.natAbs_ne_zero.mpr he),padicValNat_self]
  ring

theorem dos_adica_triple (e : ℤ) (he : e ≠ 0) : dos_adica (3*e)=dos_adica e := by
  unfold dos_adica
  rw [Int.natAbs_mul]
  have h3 : (3:ℤ).natAbs=3 := rfl
  rw [h3,padicValNat.mul (by norm_num) (Int.natAbs_ne_zero.mpr he),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]
  ring

theorem dos_adica_mitad (c : ℤ) (hc0 : c ≠ 0) (hc : c%2=0) : dos_adica (c/2)+1=dos_adica c := by
  have he : c=2*(c/2) := by omega
  have hne : c/2 ≠ 0 := by omega
  conv_rhs => rw [he]
  rw [dos_adica_doble _ hne]

theorem dos_adica_tres_mitad (c : ℤ) (hc0 : c ≠ 0) (hc : c%2=0) :
    dos_adica (3*c/2)+1=dos_adica c := by
  have he : 3*c/2=3*(c/2) := by omega
  have hne : c/2 ≠ 0 := by omega
  rw [he,dos_adica_triple _ hne,dos_adica_mitad c hc0 hc]

theorem dos_adica_cota (c : ℤ) (hc0 : c ≠ 0) : (2:ℝ)^(dos_adica c) ≤ (c.natAbs:ℝ) := by
  have hd : 2^(dos_adica c) ∣ c.natAbs := pow_padicValNat_dvd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) hd
  exact_mod_cast hle

theorem mag_real (c : ℤ) : ((mag c:ℤ):ℝ)=(c.natAbs:ℝ) := by
  have h : mag c=(c.natAbs:ℤ) := by
    unfold mag
    split
    · rename_i hn
      rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hn)]
    · rename_i hn
      rw [Int.natAbs_of_nonneg (by omega)]
  rw [h]
  simp

theorem tamano_vivo (k : ℕ) (c : ℤ) : tamano (.vivo k c)=(c.natAbs:ℝ)/((3:ℝ)^k) := by
  unfold tamano
  simp only [datos]
  rw [mag_real,coef_es_potencia]
  push_cast
  ring

def peso (θ : ℝ) (V : ℕ) : Estado → ℝ
  | .vivo 0 c => 2*θ^(dos_adica c+1)
  | .vivo 1 c => if c%2=0 then 2 else θ^(V+2)
  | _ => 0

def en_frontera : Estado → Prop
  | .vivo 0 c => c ≠ 0
  | .vivo 1 _ => True
  | _ => False

def contribucion (θ : ℝ) (V : ℕ) (s : EstadoHueco) (b : Bool) : ℝ :=
  if guardia C (paso_hueco U s b).1=false ∧ activo (paso_hueco U s b)=true then
    peso θ V (paso s.1.1 b) else 0

variable (θ : ℝ) (V : ℕ)

theorem peso_no_negativo (hθ1 : 1 ≤ θ) (z : Estado) : 0 ≤ peso θ V z := by
  have hθ0 : 0 ≤ θ := by linarith
  cases z with
  | fusion => simp [peso]
  | vivo k c =>
    cases k with
    | zero => simp only [peso]; positivity
    | succ k =>
      cases k with
      | zero => simp only [peso]; split <;> positivity
      | succ k => simp [peso]

theorem peso_uno_cota (hθ1 : 1 ≤ θ) (hθ : θ^(V+3) ≤ 4-2*θ) (c : ℤ) : peso θ V (.vivo 1 c) ≤ 2 := by
  simp only [peso]
  split
  · rfl
  · have hm : θ^(V+2) ≤ θ^(V+3) := pow_le_pow_right₀ hθ1 (by omega)
    linarith

theorem peso_uno_minimo (hθ1 : 1 ≤ θ) (z : Estado) (hz : en_frontera z) : 1 ≤ peso θ V z := by
  cases z with
  | fusion => simp [en_frontera] at hz
  | vivo k c =>
    cases k with
    | zero =>
      simp only [peso]
      have := one_le_pow₀ (n:=dos_adica c+1) hθ1
      linarith
    | succ k =>
      cases k with
      | zero =>
        simp only [peso]
        split
        · norm_num
        · exact one_le_pow₀ hθ1
      | succ k => simp [en_frontera] at hz

theorem contribucion_cota (hθ1 : 1 ≤ θ) (s : EstadoHueco) (b : Bool) :
    0 ≤ contribucion C U θ V s b ∧ contribucion C U θ V s b ≤ peso θ V (paso s.1.1 b) := by
  have hp := peso_no_negativo θ V hθ1 (paso s.1.1 b)
  unfold contribucion
  split
  · exact ⟨hp,le_rfl⟩
  · exact ⟨le_rfl,hp⟩

theorem activo_tamano (s : EstadoHueco) (b : Bool) (h : activo (paso_hueco U s b)=true) :
    tamano (paso s.1.1 b) ≤ U := by
  have h2 : (s.2 && decide (tamano (paso s.1.1 b) ≤ U))=true := by
    have := (Bool.and_eq_true_iff.mp h).2
    exact this
  simpa using (Bool.and_eq_true_iff.mp h2).2

theorem paso_cero_par (c : ℤ) (hc : c%2=0) (b : Bool) :
    paso (.vivo 0 c) b=.vivo 0 (if b then 3*c/2 else c/2) := by
  simp [paso,hc]

theorem paso_cero_impar (c : ℤ) (hc : c%2 ≠ 0) (b : Bool) :
    paso (.vivo 0 c) b=.vivo 1 (if b then (1-3*c)/2 else (3*c+1)/2) := by
  simp [paso,hc]

theorem paso_uno_par (c : ℤ) (hc : c%2=0) (b : Bool) :
    paso (.vivo 1 c) b=.vivo 1 (if b then (3*c+1-3)/2 else c/2) := by
  have h : paso (.vivo (0+1) c) b=.vivo (0+1) (if b then (3*c+1-coef (0+1))/2 else c/2) := by
    simp only [paso,hc,if_true]
  simpa [coef] using h

theorem paso_uno_impar_falso (c : ℤ) (hc : c%2 ≠ 0) :
    paso (.vivo 1 c) false=.vivo 2 ((3*c+1)/2) := by
  have h : paso (.vivo (0+1) c) false=.vivo (0+2) ((3*c+1)/2) := by
    simp [paso,hc]
  simpa using h

theorem paso_uno_impar_cierto (c : ℤ) (hc : c%2 ≠ 0) :
    paso (.vivo 1 c) true=if c=1 then .fusion else .vivo 0 (mag ((c-1)/2)) := by
  have h : paso (.vivo (0+1) c) true=if c=1 then .fusion else .vivo 0 (mag ((c-1)/2)) := by
    simp [paso,hc]
  simpa using h

/-- Una entrada no guardada deja la magnitud por encima de U. -/
theorem entrada_sin_guardia (hCU : 9*U ≤ (C:ℝ)) (s : EstadoHueco) (c : ℤ) (hs : s.1.1=.vivo 1 c)
    (hc : c%2 ≠ 0) :
    ¬(guardia C (paso_hueco U s false).1=false ∧ activo (paso_hueco U s false)=true) := by
  rintro ⟨hg,ha⟩
  have hp := paso_uno_impar_falso c hc
  have ht := activo_tamano U s false ha
  rw [hs,hp,tamano_vivo] at ht
  have hw : (paso_hueco U s false).1=(.vivo 2 ((3*c+1)/2),true) := by
    simp [paso_hueco,paso_ensayo,hs,hp,entrada]
  rw [hw] at hg
  have hgc : ¬(((3*c+1)/2).natAbs ≤ C) := by simpa [guardia] using hg
  have hlt : (C:ℝ)<(((3*c+1)/2).natAbs:ℝ) := by exact_mod_cast (Nat.lt_of_not_le hgc)
  have h9 : ((3:ℝ)^2)=9 := by norm_num
  rw [h9] at ht
  have := (div_le_iff₀ (by norm_num : (0:ℝ)<9)).mp ht
  linarith

theorem cierre_frontera (s : EstadoHueco) (hs : en_frontera s.1.1) (b : Bool)
    (hcond : guardia C (paso_hueco U s b).1=false ∧ activo (paso_hueco U s b)=true)
    (hCU : 9*U ≤ (C:ℝ)) :
    en_frontera (paso s.1.1 b) := by
  rcases hz : s.1.1 with _ | ⟨k,c⟩
  · rw [hz] at hs; simp [en_frontera] at hs
  · rw [hz] at hs
    cases k with
    | zero =>
      have hc0 : c ≠ 0 := hs
      by_cases hc : c%2=0
      · rw [paso_cero_par c hc]
        cases b <;> simp [en_frontera] <;> omega
      · rw [paso_cero_impar c hc]
        simp [en_frontera]
    | succ k =>
      cases k with
      | zero =>
        by_cases hc : c%2=0
        · rw [paso_uno_par c hc]
          simp [en_frontera]
        · cases b with
          | false => exact absurd hcond (entrada_sin_guardia C U hCU s c hz hc)
          | true =>
            rw [paso_uno_impar_cierto c hc]
            by_cases h1 : c=1
            · exfalso
              have ha := hcond.2
              have hp := paso_uno_impar_cierto c hc
              rw [if_pos h1] at hp
              have hf : (paso_hueco U s true).1.1=.fusion := by
                show paso s.1.1 true=.fusion
                rw [hz]
                exact hp
              simp [activo,GuardiasGao.vivo,hf] at ha
            · simp only [h1,if_false,en_frontera]
              unfold mag
              split <;> omega
      | succ k => simp [en_frontera] at hs

theorem deriva_frontera (hθ1 : 1 ≤ θ) (hθ : θ^(V+3) ≤ 4-2*θ) (hUV : U ≤ (2:ℝ)^V)
    (hCU : 9*U ≤ (C:ℝ)) (s : EstadoHueco) (hs : en_frontera s.1.1) :
    θ*((contribucion C U θ V s false+contribucion C U θ V s true)/2) ≤ peso θ V s.1.1 := by
  have hθ0 : 0 ≤ θ := by linarith
  have cf := contribucion_cota C U θ V hθ1 s false
  have ct := contribucion_cota C U θ V hθ1 s true
  rcases hz : s.1.1 with _ | ⟨k,c⟩
  · rw [hz] at hs; simp [en_frontera] at hs
  · rw [hz] at hs cf ct
    cases k with
    | zero =>
      have hc0 : c ≠ 0 := hs
      by_cases hc : c%2=0
      · rw [paso_cero_par c hc] at cf ct
        simp only [Bool.false_eq_true,if_false,if_true,peso] at cf ct
        rw [dos_adica_mitad c hc0 hc] at cf
        rw [dos_adica_tres_mitad c hc0 hc] at ct
        simp only [peso]
        have hp : θ*θ^(dos_adica c)=θ^(dos_adica c+1) := by ring
        nlinarith [cf.1,cf.2,ct.1,ct.2]
      · rw [paso_cero_impar c hc] at cf ct
        have hf := peso_uno_cota θ V hθ1 hθ ((3*c+1)/2)
        have ht := peso_uno_cota θ V hθ1 hθ ((1-3*c)/2)
        simp only [Bool.false_eq_true,if_false,if_true] at cf ct
        simp only [peso,dos_adica_impar c hc,Nat.zero_add,pow_one]
        nlinarith [cf.1,cf.2,ct.1,ct.2]
    | succ k =>
      cases k with
      | zero =>
        by_cases hc : c%2=0
        · rw [paso_uno_par c hc] at cf ct
          simp only [Bool.false_eq_true,if_false,if_true,peso] at cf ct
          simp only [peso,hc,if_true]
          have hA : θ*θ^(V+2)=θ^(V+3) := by ring
          by_cases hm : (c/2)%2=0
          · have hm2 : ¬((3*c+1-3)/2)%2=0 := by omega
            rw [if_pos hm] at cf
            rw [if_neg hm2] at ct
            nlinarith [cf.1,cf.2,ct.1,ct.2]
          · have hm2 : ((3*c+1-3)/2)%2=0 := by omega
            rw [if_neg hm] at cf
            rw [if_pos hm2] at ct
            nlinarith [cf.1,cf.2,ct.1,ct.2]
        · have hcf0 : contribucion C U θ V s false=0 := by
            unfold contribucion
            rw [if_neg (entrada_sin_guardia C U hCU s c hz hc)]
          have hct : contribucion C U θ V s true ≤ 2*θ^(V+1) := by
            unfold contribucion
            split
            · rename_i hcond
              rw [hz,paso_uno_impar_cierto c hc]
              by_cases h1 : c=1
              · simp [h1,peso]
                positivity
              · simp only [h1,if_false,peso]
                have ht := activo_tamano U s true hcond.2
                rw [hz,paso_uno_impar_cierto c hc,if_neg h1,tamano_vivo] at ht
                simp only [pow_zero,div_one] at ht
                have hg0 : mag ((c-1)/2) ≠ 0 := by unfold mag; split <;> omega
                have hd := dos_adica_cota _ hg0
                have hle : (2:ℝ)^(dos_adica (mag ((c-1)/2))) ≤ (2:ℝ)^V := by linarith
                have hdV : dos_adica (mag ((c-1)/2)) ≤ V :=
                  (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hle
                have hpow : θ^(dos_adica (mag ((c-1)/2))+1) ≤ θ^(V+1) :=
                  pow_le_pow_right₀ hθ1 (by omega)
                linarith
            · positivity
          rw [hcf0]
          simp only [peso,hc,if_false]
          have hA : θ*θ^(V+1)=θ^(V+2) := by ring
          nlinarith [ct.1]
      | succ k => simp [en_frontera] at hs

theorem riesgo_frontera (hθ1 : 1 ≤ θ) (hθ : θ^(V+3) ≤ 4-2*θ) (hUV : U ≤ (2:ℝ)^V)
    (hCU : 9*U ≤ (C:ℝ)) :
    ∀ (r : ℕ) (s : EstadoHueco), activo s=true → en_frontera s.1.1 →
      riesgo_hueco C U r s ≤ peso θ V s.1.1/θ^r := by
  have hθ0 : 0<θ := by linarith
  intro r
  induction r with
  | zero =>
    intro s ha hs
    simp only [riesgo_hueco,ha,if_true,pow_zero,div_one]
    exact peso_uno_minimo θ V hθ1 _ hs
  | succ r ih =>
    intro s ha hs
    have hpow : 0<θ^r := pow_pos hθ0 r
    have hrama : ∀ b, rama C U (riesgo_hueco C U r) s b ≤ contribucion C U θ V s b/θ^r := by
      intro b
      have hc := contribucion_cota C U θ V hθ1 s b
      unfold rama
      by_cases hg : guardia C (paso_hueco U s b).1=true
      · rw [if_pos hg]
        exact div_nonneg hc.1 (le_of_lt hpow)
      · have hgf : guardia C (paso_hueco U s b).1=false := by simpa using hg
        rw [if_neg hg]
        by_cases hab : activo (paso_hueco U s b)=true
        · have hfr := cierre_frontera C U s hs b ⟨hgf,hab⟩ hCU
          have hr := ih (paso_hueco U s b) hab hfr
          have hce : contribucion C U θ V s b=peso θ V (paso s.1.1 b) := by
            unfold contribucion
            rw [if_pos ⟨hgf,hab⟩]
          rw [hce]
          exact hr
        · have hf : activo (paso_hueco U s b)=false := by simpa using hab
          rw [riesgo_inactivo C U r _ hf]
          exact div_nonneg hc.1 (le_of_lt hpow)
    have hd := deriva_frontera C U θ V hθ1 hθ hUV hCU s hs
    have h0 := hrama false
    have h1 := hrama true
    simp only [riesgo_hueco,ha,if_true]
    rw [pow_succ]
    have hsum : (rama C U (riesgo_hueco C U r) s false+rama C U (riesgo_hueco C U r) s true)/2 ≤ 
        ((contribucion C U θ V s false+contribucion C U θ V s true)/2)/θ^r := by
      have : (contribucion C U θ V s false+contribucion C U θ V s true)/2/θ^r=
          (contribucion C U θ V s false/θ^r+contribucion C U θ V s true/θ^r)/2 := by ring
      rw [this]
      linarith
    have hmid : ((contribucion C U θ V s false+contribucion C U θ V s true)/2) ≤ peso θ V s.1.1/θ := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    calc
      _  ≤  ((contribucion C U θ V s false+contribucion C U θ V s true)/2)/θ^r := hsum
      _  ≤  (peso θ V s.1.1/θ)/θ^r := div_le_div_of_nonneg_right hmid (le_of_lt hpow)
      _ = peso θ V s.1.1/(θ^r*θ) := by rw [div_div,mul_comm]

/-- Frontera tras volver a k=1: riesgo de más de B pasos sin entrada. -/
theorem frontera_uno (hθ1 : 1 ≤ θ) (hθ : θ^(V+3) ≤ 4-2*θ) (hUV : U ≤ (2:ℝ)^V)
    (hCU : 9*U ≤ (C:ℝ)) (B : ℕ) :
    ∀ (n : ℕ) (s : EstadoHueco) (c : ℤ), B ≤ n → activo s=true → s.1.1=.vivo 1 c →
      riesgo_hueco C U n s ≤ 2/θ^B := by
  intro n s c hn ha hs
  have hm := riesgo_antitono C U B (n-B) s
  rw [show B+(n-B)=n by omega] at hm
  have hf := riesgo_frontera C U θ V hθ1 hθ hUV hCU B s ha (by rw [hs]; trivial)
  have hp := peso_uno_cota θ V hθ1 hθ c
  rw [hs] at hf
  have hpos : 0<θ^B := pow_pos (by linarith) B
  calc
    _  ≤  peso θ V (.vivo 1 c)/θ^B := hm.trans hf
    _  ≤  2/θ^B := div_le_div_of_nonneg_right hp (le_of_lt hpos)

/-- El primer hueco, desde (0,1). -/
theorem frontera_inicio (hθ1 : 1 ≤ θ) (hθ : θ^(V+3) ≤ 4-2*θ) (hUV : U ≤ (2:ℝ)^V)
    (hCU : 9*U ≤ (C:ℝ)) (B G : ℕ) (hG : B+1 ≤ G) :
    riesgo_hueco C U G (inicio_ensayo,true) ≤ 2/θ^B := by
  have hm := riesgo_antitono C U (B+1) (G-(B+1)) (inicio_ensayo,true)
  rw [show B+1+(G-(B+1))=G by omega] at hm
  have ha : activo (inicio_ensayo,true)=true := by simp [activo,inicio_ensayo,GuardiasGao.vivo]
  have hf := riesgo_frontera C U θ V hθ1 hθ hUV hCU (B+1) (inicio_ensayo,true) ha
    (by simp [inicio_ensayo,en_frontera])
  have hp : peso θ V (inicio_ensayo,true).1.1=2*θ := by
    simp [peso,inicio_ensayo,dos_adica]
  rw [hp] at hf
  have hθ0 : 0<θ := by linarith
  have he : 2*θ/θ^(B+1)=2/θ^B := by
    rw [pow_succ]
    field_simp
  linarith

end Frontera

/-! ## Ensamblaje abstracto -/

section Abstracto

variable (C : ℕ) (U : ℝ)

/-- Con cualquier cola de excursión ε y el potencial de frontera. -/
theorem pocas_entradas_abstracta (N h d B V : ℕ) (θ ε : ℝ) (hN : 1 ≤ N)
    (hNG : N*(d+B+1) ≤ h) (hθ1 : 1 ≤ θ) (hθ : θ^(V+3) ≤ 4-2*θ) (hUV : U ≤ (2:ℝ)^V)
    (hCU : 9*U ≤ (C:ℝ)) (hsurv : ∀ c : ℤ, SupervivenciaGao.supervivencia d c ≤ ε) :
    media h (fun bs => RepeticionGao.indicador (GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo) &&
      decide (ConteoEnsayosGao.cuenta paso_ensayo (guardia C) bs inicio_ensayo<N))) ≤ 
      alcanza U h (.vivo 0 1)+((N:ℝ)-1)*(ε+2/θ^B)+2/θ^B := by
  have hθ0 : 0<θ := by linarith
  have hβ0 : 0 ≤ 2/θ^B := by positivity
  have hε0 : 0 ≤ ε := by
    have h0 := hsurv 0
    have := (surv_cotas d (.vivo 2 0)).1
    unfold surv at this
    unfold SupervivenciaGao.supervivencia at h0
    linarith
  have hβ := frontera_uno C U θ V hθ1 hθ hUV hCU B
  have hq : ∀ s : EstadoHueco, activo s=true → guardia C s.1=true →
      riesgo_hueco C U (d+B+1) s ≤ ε+2/θ^B := by
    intro s ha hg
    obtain ⟨c,hc,_⟩ := guardia_estado C s.1 hg
    have hok : s.2=true := (Bool.and_eq_true_iff.mp ha).2
    have hs : s=((.vivo 2 c,s.1.2),true) := by
      rcases s with ⟨⟨z,f⟩,o⟩
      simp only at hc hok
      rw [hc,hok]
    rw [hs]
    have he := riesgo_entrada C U (2/θ^B) B d hβ0 hβ c s.1.2
    linarith [hsurv c]
  have hp := pocas_entradas C U N (d+B+1) h (ε+2/θ^B) (by positivity) hq hNG
  have hpot : potencial C U N (d+B+1) (ε+2/θ^B) inicio_aumentado ≤ 
      ((N:ℝ)-1)*(ε+2/θ^B)+2/θ^B := by
    have hi := frontera_inicio C U θ V hθ1 hθ hUV hCU B (d+B+1) (by omega)
    have ha : activo (inicio_aumentado.z,inicio_aumentado.ok)=true := by
      simp [activo,inicio_aumentado,inicio_ensayo,GuardiasGao.vivo]
    have hcast : ((N-1-0:ℕ):ℝ)=(N:ℝ)-1 := by
      rw [Nat.sub_zero,Nat.cast_sub hN]
      simp
    unfold potencial
    rw [if_pos ⟨ha,by simp [inicio_aumentado]; omega⟩]
    simp only [inicio_aumentado,Nat.sub_zero] at hi ⊢
    rw [show ((N-1:ℕ):ℝ)=(N:ℝ)-1 by rw [Nat.cast_sub hN]; simp]
    linarith
  linarith

end Abstracto

/-! ## Parámetros de Lagartijas: N=2^m, h=N^6, C=9h^4 -/

section Parametros

theorem crecimiento (j : ℕ) : 64*((j+10)+1) ≤ 2^(j+10) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+10=(j+10)+1 by omega,Nat.pow_succ]
    omega

theorem pow_uno_mas (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (hkx : (k:ℝ)*x ≤ 1/4) : (1+x)^k ≤ 4/3 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; norm_num
  · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hx4 : x ≤ 1/4 := by nlinarith
    have hb := one_add_mul_le_pow (a:=-x) (by linarith) k
    have hm : (1-x)^k≥3/4 := by
      have : (1+ -x)^k=(1-x)^k := by ring
      nlinarith
    have hprod : (1+x)^k*(1-x)^k ≤ 1 := by
      rw [← mul_pow]
      apply pow_le_one₀
      · nlinarith
      · nlinarith
    have hpos : 0<(1-x)^k := by linarith
    have h1 : (1+x)^k ≤ 1/(1-x)^k := by
      rw [le_div_iff₀ hpos]
      exact hprod
    have h2 : 1/(1-x)^k ≤ 4/3 := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith

theorem theta_deriva (V : ℕ) :
    (1+1/((4*(V+3):ℕ):ℝ))^(V+3) ≤ 4-2*(1+1/((4*(V+3):ℕ):ℝ)) := by
  have hn : (12:ℝ) ≤ ((4*(V+3):ℕ):ℝ) := by
    have : 12 ≤ 4*(V+3) := by omega
    exact_mod_cast this
  have hx : 0 ≤ 1/((4*(V+3):ℕ):ℝ) := by positivity
  have hx12 : 1/((4*(V+3):ℕ):ℝ) ≤ 1/12 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
  have hkx : ((V+3:ℕ):ℝ)*(1/((4*(V+3):ℕ):ℝ))=1/4 := by
    push_cast
    field_simp
  have hp := pow_uno_mas (1/((4*(V+3):ℕ):ℝ)) (V+3) hx (le_of_eq hkx)
  linarith

theorem theta_potencia (n K : ℕ) (hn : 1 ≤ n) :
    (2:ℝ)^K ≤ (1+1/(n:ℝ))^(n*K) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hb := one_add_mul_le_pow (a:=1/(n:ℝ)) (by
    have : 0 ≤ 1/(n:ℝ) := by positivity
    linarith) n
  have h2 : (2:ℝ) ≤ (1+1/(n:ℝ))^n := by
    have : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
    linarith
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h2 K

theorem log_cuarta (m : ℕ) (hm : 1 ≤ m) : Nat.log 2 (2^(4*m)+2)=4*m := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · have h4 : 4 ≤ 2^(4*m) := by
      calc 4=2^2 := by norm_num
        _  ≤  2^(4*m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

/-- H3 instanciada: excursiones de más de d=N^4(10m+3) pasos cuestan <=3/N^2. -/
theorem cola_parametros (m : ℕ) (hm : 1 ≤ m) (c : ℤ) :
    SupervivenciaGao.supervivencia ((2^m)^4*(10*m+3)) c ≤ 3/((2^m:ℕ):ℝ)^2 := by
  have ha : 2+Nat.log 2 ((2^m)^4+2) ≤ 4*m+2 := by
    rw [← pow_mul,show m*4=4*m by ring,log_cuarta m hm]
    omega
  have hd : (2^m)^4*(10*m+3)=(2^m)^4*((4*m+2)+(6*m)+1) := by ring
  have h := RelojGao.cola_excursion ((2^m)^2) ((2^m)^4) (4*m+2) (6*m) c
    (Nat.one_le_pow _ _ (by positivity)) (Nat.one_le_pow _ _ (by positivity)) ha
  rw [← hd] at h
  have hN : (0:ℝ)<((2^m:ℕ):ℝ) := by positivity
  set N : ℝ := ((2^m:ℕ):ℝ) with hNdef
  have hL : (((2^m)^2:ℕ):ℝ)=N^2 := by rw [hNdef]; push_cast; ring
  have hn : (((2^m)^4:ℕ):ℝ)=N^4 := by rw [hNdef]; push_cast; ring
  have hs : (2:ℝ)^(6*m)=N^6 := by rw [hNdef]; push_cast; rw [← pow_mul]; ring_nf
  rw [hL,hn,hs] at h
  have h1 : (N^2-1)/N^4 ≤ 1/N^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hN 2,pow_pos hN 4]
  have h2 : N^4/N^6=1/N^2 := by field_simp
  have h3 : 1/N^2+1/N^2+1/N^2=3/N^2 := by ring
  linarith

theorem presupuesto_lagartijas (m : ℕ) (hm : 10 ≤ m) :
    2^m*((2^m)^4*(10*m+3)+(96*m+12)*(19*m+3)+1) ≤ (2^m)^6 := by
  obtain ⟨j,rfl⟩ : ∃ j, m=j+10 := ⟨m-10,by omega⟩
  have hc := crecimiento j
  generalize hn : 2^(j+10)=n at hc ⊢
  generalize hk : j+10=k at hc ⊢
  have h1 : 4*(10*k+3)+4 ≤ n := by omega
  have h2 : 4*((96*k+12)*(19*k+3)+1) ≤ 8*(64*(k+1))^2 := by nlinarith
  have h3 : (64*(k+1))^2 ≤ n^2 := Nat.pow_le_pow_left hc 2
  have hn8 : 8 ≤ n := by omega
  have h4 : 8*n^2 ≤ n^5 := by
    have h83 : 8 ≤ n^3 := le_trans hn8 (Nat.le_self_pow (by norm_num) n)
    calc 8*n^2  ≤  n^3*n^2 := Nat.mul_le_mul_right _ h83
      _ = n^5 := by ring
  have h5 : n^4*(4*(10*k+3)+4) ≤ n^4*n := Nat.mul_le_mul_left _ h1
  have h6 : n^4*n=n^5 := by ring
  have e : n^4*(4*(10*k+3)+4)=4*(n^4*(10*k+3))+4*n^4 := by ring
  have hG : n^4*(10*k+3)+(96*k+12)*(19*k+3)+1 ≤ n^5 := by omega
  calc n*(n^4*(10*k+3)+(96*k+12)*(19*k+3)+1)  ≤  n*n^5 := Nat.mul_le_mul_left _ hG
    _ = n^6 := by ring

end Parametros

/-! ## Lagartijas y CF_F -/

section Final

/-- Lagartijas: con N=2^m, h=N^6 y C=9h^4, para m>=10,
    P(sigma>h y menos de N entradas admisibles) <= 3/N+66/h+1/(4h^3). -/
theorem lagartijas (m : ℕ) (hm : 10 ≤ m) :
    media ((2^m)^6) (fun bs => RepeticionGao.indicador
      (GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo) &&
        decide (ConteoEnsayosGao.cuenta paso_ensayo (guardia (9*((2^m)^6)^4)) bs inicio_ensayo<2^m))) ≤ 
      3/((2^m:ℕ):ℝ)+66/(((2^m)^6:ℕ):ℝ)+1/(4*(((2^m)^6:ℕ):ℝ)^3) := by
  set N := 2^m with hNdef
  set h := N^6 with hhdef
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
  have hh1 : 1 ≤ h := Nat.one_le_pow _ _ (by omega)
  set V := 24*m with hV
  set θ : ℝ := 1+1/((4*(V+3):ℕ):ℝ) with hθdef
  set B := (4*(V+3))*(19*m+3) with hBdef
  have hθ1 : 1 ≤ θ := by
    have : 0 ≤ 1/((4*(V+3):ℕ):ℝ) := by positivity
    linarith
  have hθ := theta_deriva V
  have hU : (((h:ℕ):ℝ))^4 ≤ (2:ℝ)^V := by
    have e1 : ((h:ℕ):ℝ)=(2:ℝ)^(6*m) := by
      rw [hhdef,hNdef]; push_cast; rw [← pow_mul]; ring_nf
    rw [e1,← pow_mul,hV]
    apply le_of_eq
    ring_nf
  have hCU : 9*((h:ℕ):ℝ)^4 ≤ ((9*h^4:ℕ):ℝ) := by push_cast; rfl
  have hB : B=(96*m+12)*(19*m+3) := by rw [hBdef]; ring
  have hNG : N*((2^m)^4*(10*m+3)+B+1) ≤ h := by
    rw [hB]
    exact presupuesto_lagartijas m hm
  have hmain := pocas_entradas_abstracta (9*h^4) (((h:ℕ):ℝ)^4) N h ((2^m)^4*(10*m+3)) B V θ
    (3/((N:ℕ):ℝ)^2) hN1 hNG hθ1 hθ hU hCU (cola_parametros m (by omega))
  have hC1 := envolvente_cf h hh1
  -- frontera: N*2/θ^B <= 1/(4h^3)
  have hNr : (0:ℝ)<((N:ℕ):ℝ) := by positivity
  have hθB : (2:ℝ)^(19*m+3) ≤ θ^B := by
    have := theta_potencia (4*(V+3)) (19*m+3) (by omega)
    rw [hBdef]
    simpa [hθdef] using this
  have hβ : ((N:ℕ):ℝ)*(2/θ^B) ≤ 1/(4*((h:ℕ):ℝ)^3) := by
    have hpos : (0:ℝ)<θ^B := by positivity
    have hN' : ((N:ℕ):ℝ)=(2:ℝ)^m := by rw [hNdef]; push_cast; ring
    have hh' : ((h:ℕ):ℝ)=(2:ℝ)^(6*m) := by rw [hhdef,hNdef]; push_cast; rw [← pow_mul]; ring_nf
    rw [hN',hh']
    rw [show (2:ℝ)^m*(2/θ^B)=2^(m+1)/θ^B by ring]
    rw [div_le_div_iff₀ hpos (by positivity)]
    have e : (2:ℝ)^(m+1)*(4*((2:ℝ)^(6*m))^3)=2^(19*m+3) := by
      rw [← pow_mul]
      have : (4:ℝ)=2^2 := by norm_num
      rw [this,← pow_add,← pow_add]
      ring_nf
    linarith
  have hexc : (((N:ℕ):ℝ)-1)*(3/((N:ℕ):ℝ)^2) ≤ 3/((N:ℕ):ℝ) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have hinv : ((N:ℕ):ℝ)⁻¹*((N:ℕ):ℝ)=1 := inv_mul_cancel₀ (ne_of_gt hNr)
    have hi2 : (((N:ℕ):ℝ)^2)⁻¹=((N:ℕ):ℝ)⁻¹*((N:ℕ):ℝ)⁻¹ := by rw [sq,mul_inv]
    rw [hi2]
    have hi0 : 0 ≤ ((N:ℕ):ℝ)⁻¹ := by positivity
    nlinarith
  have hsplit : (((N:ℕ):ℝ)-1)*(3/((N:ℕ):ℝ)^2+2/θ^B)+2/θ^B=
      (((N:ℕ):ℝ)-1)*(3/((N:ℕ):ℝ)^2)+((N:ℕ):ℝ)*(2/θ^B) := by ring
  have hU4 : ((h:ℕ):ℝ)^4=((h:ℝ))^4 := rfl
  have hsame : alcanza (((h:ℕ):ℝ)^4) h (.vivo 0 1) ≤ 66/((h:ℕ):ℝ) := hC1
  linarith [hmain,hsplit,hexc,hβ,hsame]

/-- CF_F formal: el protocolo guardado con J ensayos que caben en N entradas. -/
theorem cf_f (m : ℕ) (hm : 10 ≤ m) (J : ℕ)
    (hJ : 1+J*(duracion (9*((2^m)^6)^4)+2) ≤ 2^m) :
    1-EnsayoGao.probabilidad_fusion ((2^m)^6) (.vivo 0 1) ≤ 
      3/((2^m:ℕ):ℝ)+66/(((2^m)^6:ℕ):ℝ)+1/(4*(((2^m)^6:ℕ):ℝ)^3)+
        (1-riesgo (9*((2^m)^6)^4))^J := by
  have hs := ConteoEnsayosGao.supervivencia_por_entradas (9*((2^m)^6)^4) J ((2^m)^6) inicio_ensayo
  have hp : ConteoEnsayosGao.probabilidad_pocas (9*((2^m)^6)^4) J ((2^m)^6) inicio_ensayo ≤ 
      media ((2^m)^6) (fun bs => RepeticionGao.indicador
        (GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo) &&
          decide (ConteoEnsayosGao.cuenta paso_ensayo (guardia (9*((2^m)^6)^4)) bs inicio_ensayo<2^m))) := by
    unfold ConteoEnsayosGao.probabilidad_pocas
    apply media_mono
    intro bs _
    unfold RepeticionGao.indicador
    by_cases hv : GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo)=true
    · by_cases hc : ConteoEnsayosGao.cuenta paso_ensayo (guardia (9*((2^m)^6)^4)) bs inicio_ensayo<
          1+J*(duracion (9*((2^m)^6)^4)+2)
      · have hc2 : ConteoEnsayosGao.cuenta paso_ensayo (guardia (9*((2^m)^6)^4)) bs inicio_ensayo<2^m := by
          omega
        simp [hv,hc,hc2]
      · simp only [hv,hc,decide_false,Bool.and_false,Bool.true_and,Bool.false_eq_true,if_false]
        split <;> norm_num
    · have hvf : GuardiasGao.vivo (recorre paso_ensayo bs inicio_ensayo)=false := by simpa using hv
      simp [hvf]
  have hl := lagartijas m hm
  have hz : inicio_ensayo.1=Estado.vivo 0 1 := rfl
  rw [hz] at hs
  linarith

/-- El número de ensayos de CF_F cabe en N entradas. -/
theorem ensayos_caben (N W : ℕ) (hN : 1 ≤ N) : 1+((N-1)/(W+2))*(W+2) ≤ N := by
  have := Nat.div_mul_le_self (N-1) (W+2)
  omega

end Final


end LagartijasGao
end
end

-- Adapted from Martas.lean (Said Duran).
section
/- Martas: el lado derecho de CF_F tiende a cero. En consecuencia la cadena
   original desde (0,1) fusiona con probabilidad que tiende a 1 cuando el
   horizonte crece. Cotas de los parámetros de EF por potencias de dos. -/

noncomputable section

namespace MartasGao

open CadenaCompletaGao MomentosGao ParametrosVentanaGao EnsayoGao GuardiasGao LagartijasGao

/-! ## Parámetros de EF acotados por potencias de dos -/

theorem lineal_potencia (L : ℕ) : 8*L+46 ≤ 2^(L+6) := by
  induction L with
  | zero => norm_num
  | succ L ih => rw [show L+1+6=(L+6)+1 by ring,pow_succ]; omega

theorem cuadratica_potencia (L : ℕ) : 16*(8*L+53)^2+2 ≤ 2^(3*L+16) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    have hp : 16*(8*(L+1)+53)^2+2 ≤ 8*(16*(8*L+53)^2+2) := by ring_nf; nlinarith
    calc 16*(8*(L+1)+53)^2+2  ≤  8*(16*(8*L+53)^2+2) := hp
      _  ≤  8*2^(3*L+16) := by omega
      _ = 2^(3*(L+1)+16) := by rw [show 3*(L+1)+16=(3*L+16)+3 by ring,pow_add]; ring

theorem cantidad_cota (T L : ℕ) (hT : T+1 ≤ 2^(L+1)) : cantidad T ≤ 2^(2*L+10) := by
  unfold cantidad techo
  have h : 16*(T+1) ≤ 2^(L+5) := by
    have e : 2^(L+5)=16*2^(L+1) := by rw [show L+5=(L+1)+4 by ring,pow_add]; ring
    omega
  calc (16*(T+1))^2  ≤  (2^(L+5))^2 := Nat.pow_le_pow_left h 2
    _ = 2^(2*L+10) := by rw [← pow_mul]; congr 1; ring

theorem umbral_cota (T L : ℕ) (hT : T+1 ≤ 2^(L+1)) : umbral T ≤ 2*L+12 := by
  unfold umbral
  have hc := cantidad_cota T L hT
  have hlt : cantidad T+2<2^(2*L+11) := by
    have e : 2^(2*L+11)=2*2^(2*L+10) := by rw [show 2*L+11=(2*L+10)+1 by ring,pow_succ]; ring
    have h2 : 4 ≤ 2^(2*L+10) := by
      calc 4=2^2 := by norm_num
        _  ≤  2^(2*L+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlog := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

theorem margen_cota (T L : ℕ) (hT : T+1 ≤ 2^(L+1)) : margen T ≤ 6*L+33 := by
  unfold margen
  have hc := cantidad_cota T L hT
  have hle : cantidad T+1 ≤ 2^(2*L+11) := by
    have e : 2^(2*L+11)=2*2^(2*L+10) := by rw [show 2*L+11=(2*L+10)+1 by ring,pow_succ]; ring
    have h1 : 1 ≤ 2^(2*L+10) := Nat.one_le_two_pow
    omega
  have hclog := Nat.clog_le_of_le_pow hle
  omega

theorem horizonte_cota (T L : ℕ) (hT : T+1 ≤ 2^(L+1)) : horizonte T ≤ 2^(3*L+16) := by
  unfold horizonte
  have hc := cantidad_cota T L hT
  have hu := umbral_cota T L hT
  have hm := margen_cota T L hT
  have hl := lineal_potencia L
  have hs : umbral T+margen T+1 ≤ 2^(L+6) := by omega
  calc cantidad T*(umbral T+margen T+1)  ≤  2^(2*L+10)*2^(L+6) := Nat.mul_le_mul hc hs
    _ = 2^(3*L+16) := by rw [← pow_add]; congr 1; ring

theorem palabra_cota (T L : ℕ) (hT : T+1 ≤ 2^(L+1)) : duracion_palabra T ≤ 16*(8*L+53)^2 := by
  unfold duracion_palabra gap_salida
  have hH := horizonte_cota T L hT
  have hH1 : horizonte T+1 ≤ 2^(3*L+17) := by
    have e : 2^(3*L+17)=2*2^(3*L+16) := by rw [show 3*L+17=(3*L+16)+1 by ring,pow_succ]; ring
    have h1 : 1 ≤ 2^(3*L+16) := Nat.one_le_two_pow
    omega
  have hprod : 128*(horizonte T+1)*(T+1) ≤ 2^(4*L+25) := by
    calc 128*(horizonte T+1)*(T+1)  ≤  128*2^(3*L+17)*2^(L+1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hH1) hT
      _ = 2^(4*L+25) := by
          rw [show (128:ℕ)=2^7 by norm_num,← pow_add,← pow_add]; congr 1; ring
  have hsq : (128*(horizonte T+1)*(T+1))^2 ≤ 2^(8*L+50) := by
    calc (128*(horizonte T+1)*(T+1))^2  ≤  (2^(4*L+25))^2 := Nat.pow_le_pow_left hprod 2
      _ = 2^(8*L+50) := by rw [← pow_mul]; congr 1; ring
  have hg : 3*((128*(horizonte T+1)*(T+1))^2+1)+2 ≤ 2^(8*L+52) := by
    have e : 2^(8*L+52)=4*2^(8*L+50) := by rw [show 8*L+52=(8*L+50)+2 by ring,pow_add]; ring
    have h5 : 5 ≤ 2^(8*L+50) := by
      calc 5 ≤ 2^3 := by norm_num
        _  ≤  2^(8*L+50) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hclog := Nat.clog_le_of_le_pow hg
  have hb : Nat.clog 2 (3*((128*(horizonte T+1)*(T+1))^2+1)+2)+1 ≤ 8*L+53 := by omega
  have := Nat.pow_le_pow_left hb 2
  omega

theorem duracion_cota (T L : ℕ) (hT : T+1 ≤ 2^(L+1)) :
    horizonte T+duracion_palabra T+2 ≤ 2^(3*L+17) := by
  have hH := horizonte_cota T L hT
  have hD := palabra_cota T L hT
  have hq := cuadratica_potencia L
  have e : 2^(3*L+17)=2*2^(3*L+16) := by rw [show 3*L+17=(3*L+16)+1 by ring,pow_succ]; ring
  omega

/-! ## El tiempo de la ventana para C_m=9h^4 -/

def cota_m (m : ℕ) : ℕ := 9*((2^m)^6)^4

theorem tiempo_cota (m : ℕ) (hm : 1 ≤ m) : tiempo ((cota_m m:ℕ):ℤ) ≤ 1024*m := by
  unfold tiempo m_inicial
  have hn : ((cota_m m:ℕ):ℤ).natAbs=cota_m m := Int.natAbs_natCast _
  rw [hn]
  have hp : cota_m m=9*2^(24*m) := by
    unfold cota_m
    rw [← pow_mul,← pow_mul]
    congr 2
    ring
  have hle : 2+cota_m m ≤ 2^(24*m+4) := by
    rw [hp,pow_add]
    have : 1 ≤ 2^(24*m) := Nat.one_le_two_pow
    omega
  have hc := Nat.clog_le_of_le_pow hle
  rcases le_total 32 (Nat.clog 2 (2+cota_m m)) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-! ## Número de ensayos y riesgo -/

theorem riesgo_forma (C : ℕ) :
    riesgo C=(1/(2:ℝ)^(duracion_palabra (tiempo (C:ℤ))))/(4*((tiempo (C:ℤ):ℝ)+1)) := rfl

theorem riesgo_cota_general (T D L Dm : ℕ) (hD : D ≤ Dm) (hT : 4*(T+1) ≤ 2^(L+3)) :
    (1:ℝ)/2^(Dm+(L+3)) ≤ (1/(2:ℝ)^D)/(4*((T:ℝ)+1)) := by
  have hT4 : 4*((T:ℝ)+1) ≤ (2:ℝ)^(L+3) := by exact_mod_cast hT
  have hD2 : (2:ℝ)^D ≤ (2:ℝ)^Dm := pow_le_pow_right₀ (by norm_num) hD
  rw [div_div,pow_add]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul hD2 hT4 (by positivity) (by positivity)

theorem complemento_potencia (p : ℝ) (J : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1-p)^J ≤ 1/(1+J*p) := by
  have hb := one_add_mul_le_pow (a:=p) (by linarith) J
  have hprod : (1-p)^J*(1+p)^J ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀
    · nlinarith
    · nlinarith
  have hpos : 0<(1+p)^J := pow_pos (by linarith) J
  have hq : 0<1+(J:ℝ)*p := by positivity
  have h1 : (1-p)^J ≤ 1/(1+p)^J := by
    rw [le_div_iff₀ hpos]; exact hprod
  have h2 : 1/(1+p)^J ≤ 1/(1+(J:ℝ)*p) := one_div_le_one_div_of_le hq hb
  linarith

theorem ensayos_grandes (K m : ℕ) (hm : 10 ≤ m)
    (hbig : K+4*Nat.log 2 m+62+16*(8*Nat.log 2 m+133)^2 ≤ m) :
    (2:ℝ)^K ≤ ((((2^m-1)/(duracion (cota_m m)+2):ℕ)):ℝ)*riesgo (cota_m m) := by
  set T := tiempo ((cota_m m:ℕ):ℤ) with hTdef
  set ℓ := Nat.log 2 m with hℓ
  set L := Nat.log 2 T with hLdef
  have hT1024 : 1024 ≤ T := tiempo_minimo _
  have hTm := tiempo_cota m (by omega)
  have hTL : T+1 ≤ 2^(L+1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hmℓ : m<2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hLℓ : L ≤ ℓ+10 := by
    have hlt : T<2^(ℓ+11) := by
      have e : 2^(ℓ+11)=1024*2^(ℓ+1) := by rw [show ℓ+11=(ℓ+1)+10 by ring,pow_add]; ring
      omega
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  set W := duracion (cota_m m) with hWdef
  have hW : W+2 ≤ 2^(3*L+17) := by
    have := duracion_cota T L hTL
    simp only [hWdef,duracion]
    rw [← hTdef]
    omega
  set D := duracion_palabra T with hDdef
  have hD : D ≤ 16*(8*L+53)^2 := palabra_cota T L hTL
  have hDℓ : 16*(8*L+53)^2 ≤ 16*(8*ℓ+133)^2 := by
    have : 8*L+53 ≤ 8*ℓ+133 := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  -- número de ensayos
  set J := (2^m-1)/(W+2) with hJdef
  have hmL : 3*L+18 ≤ m := by nlinarith
  have hJ : 2^(m-(3*L+18)) ≤ J := by
    have hdm := Nat.div_add_mod (2^m-1) (W+2)
    have hmod := Nat.mod_lt (2^m-1) (show 0<W+2 by omega)
    rw [← hJdef] at hdm
    have hone : 1 ≤ 2^m := Nat.one_le_two_pow
    have h1 : 2^m ≤ (W+2)*(J+1) := by rw [Nat.mul_succ]; omega
    have h2 : (W+2)*(J+1) ≤ 2^(3*L+17)*(J+1) := Nat.mul_le_mul_right _ hW
    have h3 : 2^(3*L+17)*(2*2^(m-(3*L+18)))=2^m := by
      rw [show 2^m=2^(3*L+18)*2^(m-(3*L+18)) by rw [← pow_add]; congr 1; omega,
        show 3*L+18=(3*L+17)+1 by ring,pow_succ]
      ring
    have h4 : 2*2^(m-(3*L+18)) ≤ J+1 :=
      Nat.le_of_mul_le_mul_left (by rw [h3]; exact h1.trans h2) (by positivity)
    have h5 : 1 ≤ 2^(m-(3*L+18)) := Nat.one_le_two_pow
    omega
  -- riesgo
  have hT4 : 4*(T+1) ≤ 2^(L+3) := by
    have e : 2^(L+3)=4*2^(L+1) := by rw [show L+3=(L+1)+2 by ring,pow_add]; ring
    omega
  have hp : (1:ℝ)/2^(16*(8*L+53)^2+(L+3)) ≤ riesgo (cota_m m) := by
    rw [riesgo_forma]
    exact riesgo_cota_general T D L (16*(8*L+53)^2) hD hT4
  -- producto
  have hexp : K+(16*(8*L+53)^2+(L+3)) ≤ m-(3*L+18) := by omega
  have hJr : (2:ℝ)^(m-(3*L+18)) ≤ (J:ℝ) := by exact_mod_cast hJ
  have hpos : (0:ℝ)<2^(16*(8*L+53)^2+(L+3)) := by positivity
  calc (2:ℝ)^K = (2:ℝ)^(K+(16*(8*L+53)^2+(L+3)))*(1/2^(16*(8*L+53)^2+(L+3))) := by
        rw [pow_add]; field_simp
    _  ≤  (2:ℝ)^(m-(3*L+18))*(1/2^(16*(8*L+53)^2+(L+3))) := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp) (by positivity)
    _  ≤  (J:ℝ)*riesgo (cota_m m) :=
        mul_le_mul hJr hp (by positivity) (Nat.cast_nonneg J)

theorem cola_ensayos (K m : ℕ) (hm : 10 ≤ m)
    (hbig : K+4*Nat.log 2 m+62+16*(8*Nat.log 2 m+133)^2 ≤ m) :
    (1-riesgo (cota_m m))^((2^m-1)/(duracion (cota_m m)+2)) ≤ 1/2^K := by
  have h := ensayos_grandes K m hm hbig
  have hc := complemento_potencia (riesgo (cota_m m)) ((2^m-1)/(duracion (cota_m m)+2))
    (riesgo_no_negativo _) (riesgo_menor_uno _)
  have hpos : (0:ℝ)<2^K := by positivity
  have h2 : 1/(1+(((2^m-1)/(duracion (cota_m m)+2):ℕ):ℝ)*riesgo (cota_m m)) ≤ 1/2^K :=
    one_div_le_one_div_of_le hpos (by linarith)
  linarith

/-! ## Crecimiento: existe m con la hipótesis de tamaño -/

theorem polilog (ℓ : ℕ) (hℓ : 22 ≤ ℓ) : 2*(4*ℓ+62+16*(8*ℓ+133)^2) ≤ 2^ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ ℓ hℓ ih =>
    have hp : 2*(4*(ℓ+1)+62+16*(8*(ℓ+1)+133)^2) ≤ 2*(2*(4*ℓ+62+16*(8*ℓ+133)^2)) := by
      ring_nf; nlinarith
    calc 2*(4*(ℓ+1)+62+16*(8*(ℓ+1)+133)^2)  ≤  2*(2*(4*ℓ+62+16*(8*ℓ+133)^2)) := hp
      _  ≤  2*2^ℓ := by omega
      _ = 2^(ℓ+1) := by rw [pow_succ]; ring

theorem existe_m (K : ℕ) : ∃ m, 10 ≤ m ∧ K+3 ≤ m ∧
    K+4*Nat.log 2 m+62+16*(8*Nat.log 2 m+133)^2 ≤ m := by
  have hn22 : 22 ≤ max 22 (K+2) := le_max_left _ _
  have hnK : K+2 ≤ max 22 (K+2) := le_max_right _ _
  have hK2 : 2^(K+2) ≤ 2^(max 22 (K+2)) := Nat.pow_le_pow_right (by norm_num) hnK
  have hKl : K+2<2^(K+2) := Nat.lt_two_pow_self
  refine ⟨2^(max 22 (K+2)),?_,?_,?_⟩
  · calc 10 ≤ 2^4 := by norm_num
      _  ≤  2^(max 22 (K+2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · omega
  · rw [Nat.log_pow (by norm_num)]
    have hp := polilog (max 22 (K+2)) hn22
    have hK : 2*K ≤ 2^(max 22 (K+2)) := by
      have e : 2^(K+2)=4*2^K := by rw [pow_add]; ring
      have h2 := Nat.lt_two_pow_self (n:=K)
      omega
    omega

/-! ## Martas: la fusión es casi segura -/

theorem fusion_paso (n : ℕ) (z : Estado) :
    probabilidad_fusion n z ≤ probabilidad_fusion (n+1) z := by
  induction n generalizing z with
  | zero =>
    unfold probabilidad_fusion
    simp only [promedio]
    have h0 := fusion_no_negativa (paso z false)
    have h1 := fusion_no_negativa (paso z true)
    cases z with
    | fusion => simp [fusion,paso]
    | vivo k c =>
      have hz : fusion (Estado.vivo k c)=0 := by simp [fusion]
      rw [hz]
      linarith
  | succ n ih =>
    have h0 := ih (paso z false)
    have h1 := ih (paso z true)
    unfold probabilidad_fusion at h0 h1 ⊢
    show (promedio paso fusion n (paso z false)+promedio paso fusion n (paso z true))/2 ≤ 
      (promedio paso fusion (n+1) (paso z false)+promedio paso fusion (n+1) (paso z true))/2
    linarith

theorem fusion_monotona (h k : ℕ) (z : Estado) :
    probabilidad_fusion h z ≤ probabilidad_fusion (h+k) z := by
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (fusion_paso (h+k) z)

theorem martas (ε : ℝ) (hε : 0<ε) : ∃ h0 : ℕ, ∀ h, h0 ≤ h →
    1-probabilidad_fusion h (.vivo 0 1) ≤ ε := by
  obtain ⟨K,hK⟩ : ∃ K : ℕ, 4/(2:ℝ)^K ≤ ε := by
    obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (4/ε) (by norm_num : (1:ℝ)<2)
    refine ⟨K,?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hK
    linarith
  obtain ⟨m,hm10,hmK,hbig⟩ := existe_m K
  refine ⟨(2^m)^6,fun h hh => ?_⟩
  have hJ := ensayos_caben (2^m) (duracion (9*((2^m)^6)^4)) (Nat.one_le_two_pow)
  have hcf := cf_f m hm10 _ hJ
  have hcola := cola_ensayos K m hm10 hbig
  unfold cota_m at hcola
  have hmono := fusion_monotona ((2^m)^6) (h-(2^m)^6) (.vivo 0 1)
  rw [Nat.add_sub_cancel' hh] at hmono
  -- términos pequeños
  have hK0 : (0:ℝ)<2^K := by positivity
  have hN : (2:ℝ)^(K+3) ≤ ((2^m:ℕ):ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hmK
  have hhK : (2:ℝ)^(K+7) ≤ (((2^m)^6:ℕ):ℝ) := by
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have t1 : 3/((2^m:ℕ):ℝ) ≤ 1/2^K := by
    rw [div_le_div_iff₀ (by positivity) hK0]
    have : (2:ℝ)^(K+3)=8*2^K := by rw [pow_add]; ring
    nlinarith
  have t2 : 66/(((2^m)^6:ℕ):ℝ) ≤ 1/2^K := by
    rw [div_le_div_iff₀ (by positivity) hK0]
    have : (2:ℝ)^(K+7)=128*2^K := by rw [pow_add]; ring
    nlinarith
  have t3 : 1/(4*(((2^m)^6:ℕ):ℝ)^3) ≤ 1/2^K := by
    apply one_div_le_one_div_of_le hK0
    have h1 : (1:ℝ) ≤ (((2^m)^6:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by positivity)
    have h2 : (2:ℝ)^K ≤ (((2^m)^6:ℕ):ℝ) := by
      refine le_trans ?_ hhK
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (((2^m)^6:ℕ):ℝ) ≤ (((2^m)^6:ℕ):ℝ)^3 := by
      nlinarith [pow_le_pow_left₀ (by norm_num) h1 2]
    nlinarith
  have h4 : 4/(2:ℝ)^K=1/2^K+1/2^K+1/2^K+1/2^K := by ring
  linarith

end MartasGao
end
end

-- Adapted from Tejonas.lean (Said Duran).
section
/- Tejonas: los pares reales (x,y) bajo el mapa atajo, con sus conteos impares,
   siguen exactamente la cadena de Gao. El estado canónico de un par real
   evoluciona por `paso` con la paridad del ancla como bit. -/

namespace TejonasGao

open CadenaCompletaGao

/-! ## Mapa atajo y pares reales -/

def Tm (x : ℤ) : ℤ := if x%2=0 then x/2 else (3*x+1)/2

def imp (x : ℤ) : ℕ := if x%2=0 then 0 else 1

structure Par where
  x : ℤ
  y : ℤ
  p : ℕ
  q : ℕ

def paso_par (s : Par) : Par := ⟨Tm s.x,Tm s.y,s.p+imp s.x,s.q+imp s.y⟩

def anclax (s : Par) : Prop := s.p<s.q ∨ (s.p=s.q ∧ s.x<s.y)

instance (s : Par) : Decidable (anclax s) := by unfold anclax; infer_instance

def canon (s : Par) : Estado :=
  if s.p=s.q ∧ s.x=s.y then .fusion
  else if anclax s then .vivo (s.q-s.p) (s.y-3^(s.q-s.p)*s.x)
  else .vivo (s.p-s.q) (s.x-3^(s.p-s.q)*s.y)

def bit (s : Par) : Bool := if anclax s then decide (s.x%2=1) else decide (s.y%2=1)

def gira (s : Par) : Par := ⟨s.y,s.x,s.q,s.p⟩

theorem Tm_par (x : ℤ) (h : x%2=0) : Tm x=x/2 := by simp [Tm,h]
theorem Tm_impar (x : ℤ) (h : x%2=1) : Tm x=(3*x+1)/2 := by simp [Tm,show x%2 ≠ 0 by omega]
theorem imp_par (x : ℤ) (h : x%2=0) : imp x=0 := by simp [imp,h]
theorem imp_impar (x : ℤ) (h : x%2=1) : imp x=1 := by simp [imp,show x%2 ≠ 0 by omega]

theorem canon_fusion (s : Par) (h : s.p=s.q ∧ s.x=s.y) : canon s=.fusion := by
  simp [canon,h]

theorem canon_ancla (s : Par) (ha : anclax s) :
    canon s=.vivo (s.q-s.p) (s.y-3^(s.q-s.p)*s.x) := by
  have hf : ¬(s.p=s.q ∧ s.x=s.y) := by
    rintro ⟨h1,h2⟩; unfold anclax at ha; omega
  simp only [canon,hf,ha,if_false,if_true]

theorem canon_otro (s : Par) (hf : ¬(s.p=s.q ∧ s.x=s.y)) (ha : ¬anclax s) :
    canon s=.vivo (s.p-s.q) (s.x-3^(s.p-s.q)*s.y) := by
  simp only [canon,hf,ha,if_false]

theorem tres_impar (k : ℕ) : (3:ℤ)^k%2=1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem por_impar (A x : ℤ) (hA : A%2=1) : (A*x)%2=x%2 := by
  rw [Int.mul_emod,hA]; simp

/-! ## Transiciones de la cadena en cada nivel -/

theorem paso_nivel_par (j : ℕ) (c : ℤ) (hc : c%2=0) (b : Bool) :
    paso (.vivo (j+1) c) b=.vivo (j+1) (if b then (3*c+1-3^(j+1))/2 else c/2) := by
  simp [paso,hc,coef_es_potencia]

theorem paso_nivel_impar_falso (j : ℕ) (c : ℤ) (hc : c%2=1) :
    paso (.vivo (j+1) c) false=.vivo (j+2) ((3*c+1)/2) := by
  simp [paso,show c%2 ≠ 0 by omega]

theorem paso_nivel_impar_alto (i : ℕ) (c : ℤ) (hc : c%2=1) :
    paso (.vivo (i+2) c) true=.vivo (i+1) ((c-3^(i+1))/2) := by
  simp [paso,show c%2 ≠ 0 by omega,coef_es_potencia]

theorem paso_uno_impar (c : ℤ) (hc : c%2=1) :
    paso (.vivo 1 c) true=if c=1 then .fusion else .vivo 0 (mag ((c-1)/2)) := by
  have h : paso (.vivo (0+1) c) true=if c=1 then .fusion else .vivo 0 (mag ((c-1)/2)) := by
    simp [paso,show c%2 ≠ 0 by omega]
  simpa using h

theorem paso_cero (c : ℤ) (b : Bool) :
    paso (.vivo 0 c) b=if c%2=0 then .vivo 0 (if b then 3*c/2 else c/2)
      else .vivo 1 (if b then (1-3*c)/2 else (3*c+1)/2) := by
  simp [paso]

/-! ## Invariante de un paso con el ancla en x -/

theorem mag_pos (c : ℤ) (h : 0<c) : mag c=c := by unfold mag; split <;> omega
theorem mag_neg (c : ℤ) (h : c<0) : mag c=-c := by unfold mag; split <;> omega

/-- Nivel 0: mismos conteos y x<y. -/
theorem canon_paso_cero (x y : ℤ) (p : ℕ) (hxy : x<y) :
    canon (paso_par ⟨x,y,p,p⟩)=paso (canon ⟨x,y,p,p⟩) (bit ⟨x,y,p,p⟩) := by
  have ha : anclax ⟨x,y,p,p⟩ := Or.inr ⟨rfl,hxy⟩
  rw [canon_ancla _ ha]
  simp only [Nat.sub_self,pow_zero,one_mul,bit,ha,if_true,paso_cero]
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
    rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · -- ambos pares
    have e : paso_par ⟨x,y,p,p⟩=⟨x/2,y/2,p,p⟩ := by
      simp [paso_par,Tm_par x hx,Tm_par y hy,imp_par x hx,imp_par y hy]
    rw [e,canon_ancla _ (by unfold anclax; dsimp only; omega)]
    simp only [Nat.sub_self,pow_zero,one_mul,hx]
    rw [if_pos (by omega)]
    simp only [show ¬(0:ℤ)=1 by norm_num,decide_false,Bool.false_eq_true,if_false]
    congr 1; omega
  · -- x par, y impar
    have e : paso_par ⟨x,y,p,p⟩=⟨x/2,(3*y+1)/2,p,p+1⟩ := by
      simp [paso_par,Tm_par x hx,Tm_impar y hy,imp_par x hx,imp_impar y hy]
    rw [e,canon_ancla _ (by unfold anclax; dsimp only; omega)]
    rw [if_neg (by omega)]
    simp only [hx,show ¬(0:ℤ)=1 by norm_num,decide_false,Bool.false_eq_true,if_false,
      show p+1-p=1 by omega,pow_one]
    congr 1; omega
  · -- x impar, y par
    have e : paso_par ⟨x,y,p,p⟩=⟨(3*x+1)/2,y/2,p+1,p⟩ := by
      simp [paso_par,Tm_impar x hx,Tm_par y hy,imp_impar x hx,imp_par y hy]
    rw [e,canon_otro _ (by simp) (by simp [anclax])]
    rw [if_neg (by omega)]
    simp only [hx,decide_true,if_true,show p+1-p=1 by omega,pow_one]
    congr 1; omega
  · -- ambos impares
    have e : paso_par ⟨x,y,p,p⟩=⟨(3*x+1)/2,(3*y+1)/2,p+1,p+1⟩ := by
      simp [paso_par,Tm_impar x hx,Tm_impar y hy,imp_impar x hx,imp_impar y hy]
    rw [e,canon_ancla _ (by unfold anclax; dsimp only; omega)]
    simp only [Nat.sub_self,pow_zero,one_mul,hx,decide_true,if_true]
    rw [if_pos (by omega)]
    congr 1; omega

/-- Niveles k=j+1>=1 con el ancla en x. -/
theorem canon_paso_alto (x y : ℤ) (p j : ℕ) :
    canon (paso_par ⟨x,y,p,p+(j+1)⟩)=paso (canon ⟨x,y,p,p+(j+1)⟩) (bit ⟨x,y,p,p+(j+1)⟩) := by
  have ha : anclax ⟨x,y,p,p+(j+1)⟩ := by unfold anclax; dsimp only; omega
  rw [canon_ancla _ ha]
  simp only [bit,ha,if_true,show p+(j+1)-p=j+1 by omega]
  set A : ℤ := 3^(j+1) with hAdef
  have hA : A%2=1 := tres_impar (j+1)
  have hAx : (A*x)%2=x%2 := por_impar A x hA
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
    rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · -- ambos pares: c par, bit 0
    have hc : (y-A*x)%2=0 := by omega
    have e : paso_par ⟨x,y,p,p+(j+1)⟩=⟨x/2,y/2,p,p+(j+1)⟩ := by
      simp [paso_par,Tm_par x hx,Tm_par y hy,imp_par x hx,imp_par y hy]
    rw [e,canon_ancla _ (by unfold anclax; dsimp only; omega)]
    simp only [show p+(j+1)-p=j+1 by omega,hx,show ¬(0:ℤ)=1 by norm_num,decide_false]
    rw [paso_nivel_par j _ hc false]
    simp only [Bool.false_eq_true,if_false]
    have h2 : A*x=2*(A*(x/2)) := by
      have : x=2*(x/2) := by omega
      conv_lhs => rw [this]
      ring
    try rw [← hAdef]
    congr 1; omega
  · -- x par, y impar: c impar, bit 0, sube un nivel
    have hc : (y-A*x)%2=1 := by omega
    have e : paso_par ⟨x,y,p,p+(j+1)⟩=⟨x/2,(3*y+1)/2,p,p+(j+1)+1⟩ := by
      simp [paso_par,Tm_par x hx,Tm_impar y hy,imp_par x hx,imp_impar y hy]
    rw [e,canon_ancla _ (by unfold anclax; dsimp only; omega)]
    simp only [show p+(j+1)+1-p=j+2 by omega,hx,show ¬(0:ℤ)=1 by norm_num,decide_false]
    rw [paso_nivel_impar_falso j _ hc]
    have h2 : A*x=2*(A*(x/2)) := by
      have : x=2*(x/2) := by omega
      conv_lhs => rw [this]
      ring
    have h3 : (3:ℤ)^(j+2)*(x/2)=3*(A*(x/2)) := by rw [hAdef]; ring
    rw [h3]
    congr 1; omega
  · -- x impar, y par: c impar, bit 1, baja un nivel
    have hc : (y-A*x)%2=1 := by omega
    simp only [hx,decide_true]
    cases j with
    | zero =>
      -- de k=1 a k=0
      have hA3 : A=3 := by rw [hAdef]; norm_num
      have e : paso_par ⟨x,y,p,p+(0+1)⟩=⟨(3*x+1)/2,y/2,p+1,p+(0+1)⟩ := by
        simp [paso_par,Tm_impar x hx,Tm_par y hy,imp_impar x hx,imp_par y hy]
      rw [e]
      have hc1 : (y-A*x)%2=1 := hc
      rw [show (0:ℕ)+1=1 by rfl,paso_uno_impar _ hc1]
      by_cases h1 : y-A*x=1
      · rw [if_pos h1,canon_fusion]
        dsimp only
        constructor
        · omega
        · rw [hA3] at h1; omega
      · rw [if_neg h1]
        rw [hA3] at h1 ⊢
        by_cases hlt : (3*x+1)/2<y/2
        · rw [canon_ancla _ (by unfold anclax; dsimp only; omega)]
          simp only [show p+(0+1)-(p+1)=0 by omega,pow_zero,one_mul]
          rw [mag_pos _ (by omega)]
          congr 1; omega
        · have hne : (3*x+1)/2 ≠ y/2 := by omega
          rw [canon_otro _ (by dsimp only; omega) (by unfold anclax; dsimp only; omega)]
          simp only [show p+1-(p+(0+1))=0 by omega,pow_zero,one_mul]
          rw [mag_neg _ (by omega)]
          congr 1; omega
    | succ i =>
      set B : ℤ := 3^(i+1) with hBdef
      have hAB : A=3*B := by rw [hAdef,hBdef]; ring
      have e : paso_par ⟨x,y,p,p+(i+1+1)⟩=⟨(3*x+1)/2,y/2,p+1,p+(i+1+1)⟩ := by
        simp [paso_par,Tm_impar x hx,Tm_par y hy,imp_impar x hx,imp_par y hy]
      rw [e,canon_ancla _ (by unfold anclax; dsimp only; omega)]
      simp only [show p+(i+1+1)-(p+1)=i+1 by omega]
      rw [show i+1+1=i+2 by rfl,paso_nivel_impar_alto i _ hc]
      have h2 : B*(3*x+1)=2*(B*((3*x+1)/2)) := by
        have : 3*x+1=2*((3*x+1)/2) := by omega
        conv_lhs => rw [this]
        ring
      have h3 : B*(3*x+1)=3*(B*x)+B := by ring
      have h4 : A*x=3*(B*x) := by rw [hAB]; ring
      try rw [← hBdef]
      congr 1; omega
  · -- ambos impares: c par, bit 1, mismo nivel
    have hc : (y-A*x)%2=0 := by omega
    have e : paso_par ⟨x,y,p,p+(j+1)⟩=⟨(3*x+1)/2,(3*y+1)/2,p+1,p+(j+1)+1⟩ := by
      simp [paso_par,Tm_impar x hx,Tm_impar y hy,imp_impar x hx,imp_impar y hy]
    rw [e,canon_ancla _ (by unfold anclax; dsimp only; omega)]
    simp only [show p+(j+1)+1-(p+1)=j+1 by omega,hx,decide_true]
    rw [paso_nivel_par j _ hc true]
    simp only [if_true]
    have h2 : A*(3*x+1)=2*(A*((3*x+1)/2)) := by
      have : 3*x+1=2*((3*x+1)/2) := by omega
      conv_lhs => rw [this]
      ring
    have h3 : A*(3*x+1)=3*(A*x)+A := by ring
    try rw [← hAdef]
    congr 1; omega

/-! ## Invariante general por simetría -/

theorem canon_paso_x (s : Par) (ha : anclax s) : canon (paso_par s)=paso (canon s) (bit s) := by
  obtain ⟨x,y,p,q⟩ := s
  rcases ha with h | ⟨h,hxy⟩
  · obtain ⟨j,rfl⟩ : ∃ j, q=p+(j+1) := ⟨q-p-1,by dsimp only at h; omega⟩
    exact canon_paso_alto x y p j
  · dsimp only at h hxy
    subst h
    exact canon_paso_cero x y p hxy

theorem gira_ancla (s : Par) (hf : ¬(s.p=s.q ∧ s.x=s.y)) (ha : ¬anclax s) : anclax (gira s) := by
  unfold anclax at ha ⊢
  simp only [gira]
  omega

theorem canon_gira (s : Par) : canon (gira s)=canon s := by
  by_cases hf : s.p=s.q ∧ s.x=s.y
  · rw [canon_fusion s hf,canon_fusion]; simp only [gira]; omega
  · have hfg : ¬((gira s).p=(gira s).q ∧ (gira s).x=(gira s).y) := by
      simp only [gira]; omega
    by_cases ha : anclax s
    · have hng : ¬anclax (gira s) := by unfold anclax at ha ⊢; simp only [gira]; omega
      rw [canon_otro _ hfg hng,canon_ancla _ ha]
      rfl
    · rw [canon_ancla _ (gira_ancla s hf ha),canon_otro _ hf ha]
      rfl

theorem bit_gira (s : Par) : bit (gira s)=bit s := by
  by_cases hf : s.p=s.q ∧ s.x=s.y
  · have h1 : ¬anclax s := by unfold anclax; omega
    have h2 : ¬anclax (gira s) := by unfold anclax; simp only [gira]; omega
    unfold bit
    rw [if_neg h2,if_neg h1]
    show decide (s.x%2=1)=decide (s.y%2=1)
    simp only [hf.2]
  · by_cases ha : anclax s
    · have hng : ¬anclax (gira s) := by unfold anclax at ha ⊢; simp only [gira]; omega
      unfold bit
      rw [if_neg hng,if_pos ha]
      rfl
    · unfold bit
      rw [if_pos (gira_ancla s hf ha),if_neg ha]
      rfl

theorem canon_paso (s : Par) : canon (paso_par s)=paso (canon s) (bit s) := by
  by_cases hf : s.p=s.q ∧ s.x=s.y
  · rw [canon_fusion s hf]
    have h2 : (paso_par s).p=(paso_par s).q ∧ (paso_par s).x=(paso_par s).y := by
      obtain ⟨h1,h2⟩ := hf
      simp only [paso_par,h1,h2,and_self]
    rw [canon_fusion _ h2]
    simp [paso]
  · by_cases ha : anclax s
    · exact canon_paso_x s ha
    · have hg := canon_paso_x (gira s) (gira_ancla s hf ha)
      have e : paso_par (gira s)=gira (paso_par s) := rfl
      rw [e,canon_gira,canon_gira,bit_gira] at hg
      exact hg

/-! ## Clases residuales: representación afín -/

structure Rep where
  p : ℕ
  a : ℤ
  q : ℕ
  b : ℤ

def par_rep (R : Rep) (m : ℤ) : Par := ⟨3^R.p*m+R.a,3^R.q*m+R.b,R.p,R.q⟩

def sig (R : Rep) (d : ℤ) : Rep :=
  ⟨R.p+imp (3^R.p*d+R.a),Tm (3^R.p*d+R.a),R.q+imp (3^R.q*d+R.b),Tm (3^R.q*d+R.b)⟩

theorem afin (P : ℕ) (a d l : ℤ) :
    Tm (3^P*(2*l+d)+a)=3^(P+imp (3^P*d+a))*l+Tm (3^P*d+a) ∧
      imp (3^P*(2*l+d)+a)=imp (3^P*d+a) := by
  set z := 3^P*d+a with hz
  have hx : 3^P*(2*l+d)+a=2*(3^P*l)+z := by rw [hz]; ring
  rw [hx]
  rcases Int.emod_two_eq_zero_or_one z with h | h
  · have h2 : (2*(3^P*l)+z)%2=0 := by omega
    rw [Tm_par _ h2,Tm_par _ h,imp_par _ h2,imp_par _ h,Nat.add_zero]
    constructor
    · omega
    · rfl
  · have h2 : (2*(3^P*l)+z)%2=1 := by omega
    rw [Tm_impar _ h2,Tm_impar _ h,imp_impar _ h2,imp_impar _ h,pow_succ]
    constructor
    · have e : 3*(2*(3^P*l)+z)+1=2*(3^P*3*l)+(3*z+1) := by ring
      rw [e]
      omega
    · rfl

theorem paso_rep (R : Rep) (d l : ℤ) :
    paso_par (par_rep R (2*l+d))=par_rep (sig R d) l := by
  obtain ⟨h1,h2⟩ := afin R.p R.a d l
  obtain ⟨h3,h4⟩ := afin R.q R.b d l
  simp only [paso_par,par_rep,sig,h1,h2,h3,h4]

theorem ancla_rep (R : Rep) (m : ℤ) : anclax (par_rep R m) ↔ anclax (par_rep R 0) := by
  unfold anclax par_rep
  simp only [mul_zero,zero_add]
  constructor
  · rintro (h | ⟨h1,h2⟩)
    · exact Or.inl h
    · right; refine ⟨h1,?_⟩; rw [h1] at h2; linarith
  · rintro (h | ⟨h1,h2⟩)
    · exact Or.inl h
    · right; refine ⟨h1,?_⟩; rw [h1]; linarith

theorem canon_rep (R : Rep) (m : ℤ) : canon (par_rep R m)=canon (par_rep R 0) := by
  have hf : (R.p=R.q ∧ 3^R.p*m+R.a=3^R.q*m+R.b) ↔ (R.p=R.q ∧ R.a=R.b) := by
    constructor
    · rintro ⟨h1,h2⟩; rw [h1] at h2; exact ⟨h1,by linarith⟩
    · rintro ⟨h1,h2⟩; rw [h1,h2]; exact ⟨rfl,rfl⟩
  by_cases hfu : R.p=R.q ∧ R.a=R.b
  · rw [canon_fusion _ (by simp only [par_rep]; exact hf.mpr hfu),
      canon_fusion _ (by simp only [par_rep,mul_zero,zero_add]; exact hfu)]
  · have hf1 : ¬((par_rep R m).p=(par_rep R m).q ∧ (par_rep R m).x=(par_rep R m).y) := by
      simp only [par_rep]; exact fun h => hfu (hf.mp h)
    have hf0 : ¬((par_rep R 0).p=(par_rep R 0).q ∧ (par_rep R 0).x=(par_rep R 0).y) := by
      simp only [par_rep,mul_zero,zero_add]; exact hfu
    by_cases ha : anclax (par_rep R 0)
    · have ham := (ancla_rep R m).mpr ha
      rw [canon_ancla _ ham,canon_ancla _ ha]
      have hpq : R.p ≤ R.q := by unfold anclax par_rep at ha; dsimp only at ha; omega
      simp only [par_rep,mul_zero,zero_add]
      congr 1
      have e : (3:ℤ)^(R.q-R.p)*3^R.p=3^R.q := by rw [← pow_add]; congr 1; omega
      rw [mul_add,← mul_assoc,e]
      ring
    · have ham : ¬anclax (par_rep R m) := fun h => ha ((ancla_rep R m).mp h)
      rw [canon_otro _ hf1 ham,canon_otro _ hf0 ha]
      have hqp : R.q ≤ R.p := by unfold anclax par_rep at ha; dsimp only at ha; omega
      simp only [par_rep,mul_zero,zero_add]
      congr 1
      have e : (3:ℤ)^(R.p-R.q)*3^R.q=3^R.p := by rw [← pow_add]; congr 1; omega
      rw [mul_add,← mul_assoc,e]
      ring

theorem decide_uno_mas (z : ℤ) : decide ((1+z)%2=1)=!decide (z%2=1) := by
  by_cases hz : z%2=1
  · have h : ¬((1+z)%2=1) := by omega
    simp [hz,h]
  · have h : (1+z)%2=1 := by omega
    simp [hz,h]

theorem bit_rep (R : Rep) : bit (par_rep R 1)=!bit (par_rep R 0) := by
  have ha := ancla_rep R 1
  have hp1 : ((3:ℤ)^R.p+R.a)%2=(1+R.a)%2 := by
    have := tres_impar R.p; omega
  have hq1 : ((3:ℤ)^R.q+R.b)%2=(1+R.b)%2 := by
    have := tres_impar R.q; omega
  by_cases h0 : anclax (par_rep R 0)
  · have h1 := ha.mpr h0
    unfold bit
    rw [if_pos h1,if_pos h0]
    simp only [par_rep,mul_one,mul_zero,zero_add,hp1]
    exact decide_uno_mas R.a
  · have h1 : ¬anclax (par_rep R 1) := fun h => h0 (ha.mp h)
    unfold bit
    rw [if_neg h1,if_neg h0]
    simp only [par_rep,mul_one,mul_zero,zero_add,hq1]
    exact decide_uno_mas R.b

theorem sig_canon (R : Rep) (d : ℤ) :
    canon (par_rep (sig R d) 0)=paso (canon (par_rep R 0)) (bit (par_rep R d)) := by
  have h := paso_rep R d 0
  simp only [mul_zero,zero_add] at h
  rw [← h,canon_paso,canon_rep R d]

/-! ## Transporte: suma sobre clases = promedio de la cadena -/

def iter (t : ℕ) (s : Par) : Par := (paso_par)^[t] s

theorem suma_pares (n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2*n),g i=∑ l ∈ Finset.range n,(g (2*l)+g (2*l+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by ring,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ]
    ring

theorem suma_rep (f : Estado → ℝ) (t : ℕ) : ∀ R : Rep,
    ∑ m ∈ Finset.range (2^t),f (canon (iter t (par_rep R m)))=
      (2:ℝ)^t*MomentosGao.promedio paso f t (canon (par_rep R 0)) := by
  induction t with
  | zero =>
    intro R
    simp [iter,MomentosGao.promedio]
  | succ t ih =>
    intro R
    rw [pow_succ,mul_comm (2^t) 2,suma_pares]
    have hd : ∀ (d : ℕ) (l : ℕ), d<2 →
        f (canon (iter (t+1) (par_rep R ((2*l+d:ℕ):ℤ))))=
          f (canon (iter t (par_rep (sig R d) l))) := by
      intro d l _
      simp only [iter,Function.iterate_succ_apply]
      congr 3
      rw [← paso_rep R d l]
      push_cast
      ring_nf
    have h0 : ∀ l ∈ Finset.range (2^t),
        f (canon (iter (t+1) (par_rep R ((2*l:ℕ):ℤ))))+f (canon (iter (t+1) (par_rep R ((2*l+1:ℕ):ℤ))))=
          f (canon (iter t (par_rep (sig R 0) l)))+f (canon (iter t (par_rep (sig R 1) l))) := by
      intro l _
      have a := hd 0 l (by norm_num)
      have b := hd 1 l (by norm_num)
      simp only [Nat.add_zero,Nat.cast_zero,Nat.cast_one] at a b
      rw [a,b]
    rw [Finset.sum_congr rfl h0,Finset.sum_add_distrib,ih (sig R 0),ih (sig R 1),
      sig_canon,sig_canon]
    rw [bit_rep R]
    simp only [MomentosGao.promedio]
    cases bit (par_rep R 0) <;> simp only [Bool.not_false,Bool.not_true] <;> ring

/-- Transporte: pares (n,n+1) con n<2^t frente a la cadena desde (0,1). -/
theorem transporte (f : Estado → ℝ) (t : ℕ) :
    ∑ n ∈ Finset.range (2^t),f (canon (iter t ⟨n,n+1,0,0⟩))=
      (2:ℝ)^t*MomentosGao.promedio paso f t (.vivo 0 1) := by
  have h := suma_rep f t ⟨0,0,0,1⟩
  have e : ∀ m : ℤ, par_rep ⟨0,0,0,1⟩ m=⟨m,m+1,0,0⟩ := by
    intro m; simp [par_rep]
  have c0 : canon (par_rep ⟨0,0,0,1⟩ 0)=.vivo 0 1 := by
    rw [e]; rw [canon_ancla _ (by unfold anclax; dsimp only; omega)]; norm_num
  rw [c0] at h
  simp only [e] at h
  exact h

/-! ## Periodicidad: el estado a tiempo t sólo depende de n módulo 2^t -/

theorem iter_rep (t : ℕ) : ∀ (R : Rep) (r : ℕ), ∃ R' : Rep, ∀ m' : ℤ,
    iter t (par_rep R (2^t*m'+r))=par_rep R' m' := by
  induction t with
  | zero =>
    intro R r
    refine ⟨⟨R.p,3^R.p*r+R.a,R.q,3^R.q*r+R.b⟩,fun m' => ?_⟩
    simp only [iter,Function.iterate_zero,id,pow_zero,one_mul,par_rep]
    congr 1 <;> ring
  | succ t ih =>
    intro R r
    obtain ⟨R',hR'⟩ := ih (sig R (r%2:ℕ)) (r/2)
    refine ⟨R',fun m' => ?_⟩
    have e : (2:ℤ)^(t+1)*m'+(r:ℤ)=2*(2^t*m'+((r/2:ℕ):ℤ))+((r%2:ℕ):ℤ) := by
      have hr : (r:ℤ)=2*((r/2:ℕ):ℤ)+((r%2:ℕ):ℤ) := by omega
      rw [pow_succ]
      linarith
    simp only [iter,Function.iterate_succ_apply] at hR' ⊢
    rw [e,paso_rep]
    exact hR' m'

theorem canon_modulo (t n : ℕ) :
    canon (iter t ⟨n,n+1,0,0⟩)=canon (iter t ⟨(n%2^t:ℕ),(n%2^t:ℕ)+1,0,0⟩) := by
  have e : ∀ m : ℤ, par_rep ⟨0,0,0,1⟩ m=⟨m,m+1,0,0⟩ := by intro m; simp [par_rep]
  obtain ⟨R',hR'⟩ := iter_rep t ⟨0,0,0,1⟩ (n%2^t)
  have h1 := hR' ((n/2^t:ℕ):ℤ)
  have h0 := hR' 0
  have hn : (2:ℤ)^t*((n/2^t:ℕ):ℤ)+((n%2^t:ℕ):ℤ)=(n:ℤ) := by
    have := Nat.div_add_mod n (2^t)
    exact_mod_cast this
  rw [hn,e] at h1
  rw [mul_zero,zero_add,e] at h0
  rw [h1,h0,canon_rep R' ((n/2^t:ℕ):ℤ)]

end TejonasGao
end

/-! Exact shortcut prefixes, including the alternating sum in ordinary time. -/

namespace AlternatingSieve
open Function Finset Filter OMA.S_oeis_a386437
open scoped Classical

def T (n : ℕ) := if n%2=0 then n/2 else (3*n+1)/2

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, n => (if n%2=0 then 0 else 1) + count i (T n)

def sign : ℕ → ℕ → ℤ
  | 0, _ => 1
  | i+1, n => (if n%2=0 then -1 else 1) * sign i (T n)

def cost : ℕ → ℕ → ℤ
  | 0, _ => 0
  | i+1, n => if n%2=0 then (n:ℤ) - cost i (T n)
              else -(2*(n:ℤ)+1) + cost i (T n)

def Fuse (h x y : ℕ) := T^[h] x = T^[h] y ∧ count h x = count h y
def jump (h x d : ℕ) := cost h (x+d) - cost h x

lemma sign_cases (h x : ℕ) : sign h x = 1 ∨ sign h x = -1 := by
  induction h generalizing x with
  | zero => simp [sign]
  | succ h ih =>
    rw [sign]
    split <;> rcases ih (T x) with a|a <;> simp [a]

lemma sign_eq (h x : ℕ) : sign h x = (-1:ℤ)^(h + count h x) := by
  induction h generalizing x with
  | zero => simp [sign,count]
  | succ h ih =>
    rw [sign,count,ih]
    by_cases e : x%2=0
    · simp only [e,if_true,zero_add]
      rw [show h+1+count h (T x)=h+count h (T x)+1 by omega,pow_succ']
    · simp only [e,if_false,one_mul]
      rw [show h+1+(1+count h (T x))=h+count h (T x)+2 by omega,pow_add]
      ring

lemma count_add (h k x : ℕ) :
    count (h+k) x = count h x + count k (T^[h] x) := by
  induction h generalizing x with
  | zero => simp [count]
  | succ h ih => rw [Nat.succ_add,count,ih,count,iterate_succ_apply,Nat.add_assoc]

lemma cost_add (h k x : ℕ) :
    cost (h+k) x = cost h x + sign h x * cost k (T^[h] x) := by
  induction h generalizing x with
  | zero => simp [cost,sign]
  | succ h ih =>
    rw [Nat.succ_add,cost,ih,cost,sign,iterate_succ_apply]
    split <;> ring

lemma Fuse.extend {h x y : ℕ} (f : Fuse h x y) (k : ℕ) : Fuse (h+k) x y := by
  have e (z : ℕ) : T^[h+k] z = T^[k] (T^[h] z) := by rw [add_comm,iterate_add_apply]
  unfold Fuse
  rw [e,e,count_add,count_add,f.1,f.2]
  exact ⟨rfl,rfl⟩

lemma jump_fixed {h x d : ℕ} (f : Fuse h x (x+d)) (k : ℕ) :
    jump (h+k) x d = jump h x d := by
  unfold jump
  rw [cost_add,cost_add,sign_eq,sign_eq,f.1,f.2]
  ring

-- Binary lifting as in the earlier MixedTriple.shortcut_dyadic_shift_with_count.
theorem lift (k x u : ℕ) :
    T^[k] (x + 2^k*u) = T^[k] x + 3^count k x*u ∧
    count k (x+2^k*u) = count k x := by
  induction k generalizing x u with
  | zero => simp [count]
  | succ k ih =>
    have pad : (2:ℕ)^(k+1)*u = 2*(2^k*u) := by rw [pow_succ]; ring
    have same : (x+2^(k+1)*u)%2=x%2 := by rw [pad]; omega
    simp only [iterate_succ_apply,count,same]
    by_cases even : x%2=0
    · have step : T (x+2^(k+1)*u) = T x + 2^k*u := by
        unfold T
        rw [same]
        simp only [even,if_true,pad]
        omega
      simpa only [step,even,if_true,zero_add] using ih (T x) u
    · have step : T (x+2^(k+1)*u) = T x + 2^k*(3*u) := by
        unfold T
        rw [same]
        simp only [even,if_false,pad]
        rw [show 2^k*(3*u) = 3*(2^k*u) by ring]
        omega
      obtain ⟨value,num⟩ := ih (T x) (3*u)
      simp only [step,even,if_false,value,num, and_true]
      rw [pow_add,pow_one]
      ring

lemma Fuse.shift {h x y : ℕ} (f : Fuse h x y) (u : ℕ) :
    Fuse h (x+2^h*u) (y+2^h*u) := by
  unfold Fuse
  rw [(lift h x u).1,(lift h y u).1,(lift h x u).2,(lift h y u).2,f.1,f.2]
  exact ⟨rfl,rfl⟩

lemma cost_shift (m k x u : ℕ) :
    (cost k (x+2^k*(m*u)) : ZMod m) = (cost k x : ZMod m) := by
  induction k generalizing x u with
  | zero => simp [cost]
  | succ k ih =>
    have pad : (2:ℕ)^(k+1)*(m*u) = 2*(2^k*(m*u)) := by rw [pow_succ]; ring
    have same : (x+2^(k+1)*(m*u))%2=x%2 := by rw [pad]; omega
    have cast : ((↑(x+2^(k+1)*(m*u)) : ℤ) : ZMod m) = (x:ZMod m) := by simp
    rw [cost,cost,same]
    by_cases even : x%2=0
    · have step : T (x+2^(k+1)*(m*u)) = T x + 2^k*(m*u) := by
        unfold T
        rw [same]
        simp only [even,if_true,pad]
        omega
      simp only [even,if_true,step,Int.cast_sub,cast,ih,Int.cast_natCast]
    · have step : T (x+2^(k+1)*(m*u)) = T x + 2^k*(m*(3*u)) := by
        unfold T
        rw [same]
        simp only [even,if_false,pad]
        rw [show 2^k*(m*(3*u)) = 3*(2^k*(m*u)) by ring]
        omega
      simp only [even,if_false,step,Int.cast_add,Int.cast_neg,Int.cast_mul,cast,ih,Int.cast_natCast]

end AlternatingSieve

/-! Two short adjacent fusions give incompatible alternating costs.
The mixed difference around the four starting points is a unit. -/

namespace AlternatingSieve
open Function Finset
open scoped Classical

variable {m : ℕ}

def fixes (S : Finset (ZMod m)) (v : ZMod m) := ∀ w, w+v ∈ S ↔ w ∈ S

lemma fixes_neg {S : Finset (ZMod m)} {v : ZMod m} (h : fixes S (-v)) : fixes S v := by
  intro w
  simpa using (h (w+v)).symm

lemma fixes_sub {S : Finset (ZMod m)} {u v : ZMod m} (a : fixes S u) (b : fixes S v) :
    fixes S (u-v) := by
  intro w
  rw [← add_sub_assoc,sub_eq_add_neg,fixes_neg (v:=-v) (by simpa using b) (w+u),a w]

lemma fixes_unit [NeZero m] {S : Finset (ZMod m)} {v : ZMod m}
    (unit : IsUnit v) (h : fixes S v) : S = ∅ ∨ S = univ := by
  have act (x : ZMod m) (k : ℕ) : x+(k:ZMod m)*v ∈ S ↔ x ∈ S := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,h _,ih]
  rcases eq_empty_or_nonempty S with a|⟨x,hx⟩
  · exact Or.inl a
  right
  apply eq_univ_of_forall
  intro y
  obtain ⟨z,hz⟩ : ∃ z, v*z = y-x := by
    obtain ⟨u,hu⟩ := unit
    exact ⟨(↑u⁻¹:ZMod m)*(y-x),by rw [← hu,← mul_assoc,Units.mul_inv,one_mul]⟩
  have := (act x z.val).mpr hx
  rw [ZMod.natCast_zmod_val] at this
  have e : x + z*v = y := by rw [mul_comm z v,hz]; abel
  rwa [e] at this

set_option maxHeartbeats 800000 in
lemma left_four (x : ℕ) (hx : x%16=2) :
    Fuse 4 x (x+1) ∧ 8*jump 4 x 1 = -(35*(x:ℤ)+42) := by
  have e (y : ℕ) : T y = (if y%2=0 then y/2 else (3*y+1)/2) := rfl
  simp only [Fuse,jump,show (4:ℕ)=Nat.succ 3 by rfl,iterate_succ_apply,iterate_zero_apply,
    count,cost,e]
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma right_four (x : ℕ) (hx : x%16=4) :
    Fuse 4 x (x+1) ∧ 8*jump 4 x 1 = -(10*(x:ℤ)+8) := by
  simp only [Fuse,jump,show (4:ℕ)=Nat.succ 3 by rfl,iterate_succ_apply,iterate_zero_apply,
    count,cost,T]
  split_ifs <;> omega

theorem diamond {h x d : ℕ} (depth : 4 ≤ h) (pattern : x%16=2) (shift : d%16=2)
    (base : (x:ZMod m) = -2) (delta : (d:ZMod m) = 0) (two : IsUnit (2:ZMod m)) :
    (jump h x d : ZMod m) - (jump h (x+1) d : ZMod m) = 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le depth
  have square : jump (4+k) x d - jump (4+k) (x+1) d =
      jump (4+k) x 1 - jump (4+k) (x+d) 1 := by
    unfold jump
    rw [show x+1+d=x+d+1 by omega]
    ring
  obtain ⟨f,a⟩ := left_four x pattern
  obtain ⟨g,b⟩ := right_four (x+d) (by omega)
  rw [jump_fixed f,jump_fixed g] at square
  have E : 8*(jump (4+k) x d - jump (4+k) (x+1) d) =
      -(35*(x:ℤ)+42) + (10*((x+d:ℕ):ℤ)+8) := by linarith only [square,a,b]
  have z := congrArg (Int.cast (R:=ZMod m)) E
  push_cast at z
  rw [base,delta] at z
  apply (show IsUnit (8:ZMod m) by convert two.pow 3 using 1; norm_num).mul_right_inj.mp
  rw [z]
  ring

end AlternatingSieve

/-! Transfer the published adjacent-pair theorem to any fixed displacement.
All estimates count actual binary residue classes, with both clocks equal. -/

namespace AlternatingSieve
open Function Finset Filter TejonasGao CadenaCompletaGao
open scoped Classical

lemma rotate_sum {α : Type*} [AddCommMonoid α] [IsCancelAdd α] {q : ℕ} (f : ℕ → α)
    (period : ∀ i, f (i+q) = f i) (d : ℕ) :
    (∑ i ∈ range q, f (i+d)) = ∑ i ∈ range q, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step := sum_range_succ' (fun i => f (i+d)) q
    rw [sum_range_succ] at step
    simp only [zero_add,show q+d=d+q by omega,period d] at step
    simp_rw [show ∀ i, i+(d+1)=i+1+d from fun _ => by omega]
    exact (add_right_cancel step).symm.trans ih

lemma iter_eq (h x y u v : ℕ) :
    iter h ⟨x,y,u,v⟩ = ⟨T^[h] x,T^[h] y,u+count h x,v+count h y⟩ := by
  have E (z : ℕ) : Tm z = ↑(T z) := by
    unfold Tm T
    split <;> split <;> omega
  have I (z : ℕ) : imp z = if z%2=0 then 0 else 1 := by
    unfold imp
    split <;> split <;> omega
  unfold iter
  induction h generalizing x y u v with
  | zero => simp [count]
  | succ h ih =>
    rw [iterate_succ_apply,paso_par]
    simp only [E,I,ih,count,Nat.add_assoc,iterate_succ_apply]

lemma balanced (h n : ℕ) :
    canon (iter h ⟨n,(n:ℤ)+1,0,0⟩) = .fusion ↔ Fuse h n (n+1) := by
  have e := iter_eq h n (n+1) 0 0
  push_cast at e
  rw [e]
  unfold canon
  split
  · rename_i he
    simp only [Nat.zero_add,Int.natCast_inj] at he
    exact iff_of_true rfl ⟨he.2,he.1⟩
  · rename_i he
    simp only [Nat.zero_add,Int.natCast_inj] at he
    split <;> simp [Fuse] <;> tauto

noncomputable def fail (h d n : ℕ) : ℝ := if Fuse h n (n+d) then 0 else 1

lemma adjacent (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∑ n ∈ range (2^h), fail h 1 n ≤ (2:ℝ)^h * ε := by
  obtain ⟨h0,hh⟩ := MartasGao.martas ε p
  filter_upwards [eventually_ge_atTop h0] with h hi
  have e (n : ℕ) :
      fail h 1 n = 1 - EnsayoGao.fusion (canon (iter h ⟨n,(n:ℤ)+1,0,0⟩)) := by
    unfold fail EnsayoGao.fusion
    simp only [balanced]
    split <;> norm_num
  simp_rw [e]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,transporte]
  push_cast
  have b := mul_le_mul_of_nonneg_left (hh h hi) (by positivity : 0 ≤ (2:ℝ)^h)
  unfold EnsayoGao.probabilidad_fusion at b
  linarith only [b]

lemma adjacent_period (h n : ℕ) : fail h 1 (n+2^h) = fail h 1 n := by
  have e := canon_modulo h (n+2^h)
  rw [Nat.add_mod_right,← canon_modulo] at e
  unfold fail
  simp_rw [← balanced,e]

lemma fail_sum (h d : ℕ) : ∑ n ∈ range (2^h), fail h d n ≤
    d * ∑ n ∈ range (2^h), fail h 1 n := by
  induction d with
  | zero => simp [fail,Fuse]
  | succ d ih =>
    have step (n : ℕ) : fail h (d+1) n ≤ fail h d n + fail h 1 (n+d) := by
      unfold fail
      rw [← Nat.add_assoc]
      have comb (b : Fuse h n (n+d)) (c : Fuse h (n+d) (n+d+1)) :
          Fuse h n (n+d+1) := ⟨b.1.trans c.1,b.2.trans c.2⟩
      split_ifs <;> first | norm_num1; done | solve_by_elim
    have est := sum_le_sum (s:=range (2^h)) (fun n _ => step n)
    rw [sum_add_distrib,rotate_sum _ (adjacent_period h)] at est
    rw [Nat.cast_succ,add_mul,one_mul]
    exact est.trans (add_le_add ih le_rfl)

theorem displacement (d : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∑ n ∈ range (2^h), fail h d n ≤ (2:ℝ)^h / 64 := by
  filter_upwards [adjacent (1/(64*((d:ℝ)+1))) (by positivity)] with h hh
  apply (fail_sum h d).trans
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
  field_simp
  nlinarith [show 0 < (2:ℝ)^h by positivity]

end AlternatingSieve

/-! Steering an odd residue by choosing a finite parity word. -/
namespace AlternatingSieve
open Function Finset
open scoped Classical
variable {m : ℕ}

lemma affine_permutation {q t : ℕ} (coprime : q.Coprime t) (y : ℕ) :
    Set.SurjOn (fun i => (y+t*i)%q) (↑(range q)) (↑(range q)) := by
  by_cases zero : q = 0
  · simp [zero,Set.SurjOn]
  apply surjOn_of_injOn_of_card_le _ _ _ le_rfl
  · intro i _
    exact mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero zero))
  · intro i hi j hj e
    have e' : y+t*i ≡ y+t*j [MOD q] := e
    exact (((Nat.ModEq.refl y).add_left_cancel e').cancel_left_of_coprime coprime).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)

lemma choose_parity {z w : ZMod m} (odd : Odd m) {j x : ℕ}
    (start : (x:ZMod m) = z) (finish : (T^[j] x:ZMod m) = w) {p : ℕ} (hp : p < 2) :
    ∃ x' : ℕ, (x':ZMod m) = z ∧ (T^[j] x':ZMod m) = w ∧ T^[j] x' % 2 = p := by
  by_cases e : T^[j] x % 2 = p
  · exact ⟨x,start,finish,e⟩
  refine ⟨x+2^j*m,by simp [start],?_,?_⟩
  · rw [(lift j x m).1]
    simp [finish]
  · rw [(lift j x m).1]
    have o : Odd (3^count j x * m) := (Odd.pow (by decide : Odd (3:ℕ))).mul odd
    have : 3^count j x * m % 2 = 1 := Nat.odd_iff.mp o
    omega

lemma finite_closed {α : Type*} [Fintype α] (P : α → Prop) (f : α → α)
    (inj : Injective f) (closed : ∀ x, P x → P (f x)) : ∀ x, P (f x) → P x := by
  let S := univ.filter P
  have E : S.image f = S := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ inj])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,closed x (mem_filter.mp hx).2⟩
  intro x hx
  have h : f x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  rw [← E] at h
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  exact inj e ▸ (mem_filter.mp hy).2

def reach (z w : ZMod m) := ∃ j x : ℕ, (x:ZMod m) = z ∧ (T^[j] x:ZMod m) = w

theorem steer [NeZero m] (odd : Odd m) (three : IsUnit (3:ZMod m)) (z w : ZMod m) :
    reach z w := by
  have two : IsUnit (2:ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr odd)
  have dblinj : Injective (fun y : ZMod m => 2*y) := fun _ _ e => two.mul_right_inj.mp e
  have half (y : ZMod m) (hy : reach z (2*y)) : reach z y := by
    obtain ⟨j,x,hx,ht⟩ := hy
    obtain ⟨b,hb,hv,he⟩ := choose_parity odd hx ht (show 0<2 by decide)
    refine ⟨j+1,b,hb,?_⟩
    rw [iterate_succ_apply']
    apply two.mul_right_inj.mp
    have e : 2*T (T^[j] b) = T^[j] b := by rw [T,if_pos he]; omega
    rw [← hv,← Nat.cast_ofNat (R:=ZMod m) (n:=2),← Nat.cast_mul,e]
  have dbl (y : ZMod m) (hy : reach z y) : reach z (2*y) := by
    by_contra no
    apply finite_closed (fun u => ¬ reach z u) _ dblinj (fun t h v => h (half t v)) _ no hy
  have triple (y : ZMod m) (hy : reach z y) : reach z (3*y+1) := by
    obtain ⟨j,x,hx,ht⟩ := hy
    obtain ⟨b,hb,hv,he⟩ := choose_parity odd hx ht (show 1<2 by decide)
    have h := dbl (T^[j+1] b) ⟨j+1,b,hb,rfl⟩
    have e : 2*T (T^[j] b) = 3*T^[j] b + 1 := by rw [T,if_neg (by omega)]; omega
    have eq := congrArg (Nat.cast (R:=ZMod m)) e
    push_cast at eq
    rwa [iterate_succ_apply',eq,hv] at h
  have advance (y : ZMod m) (hy : reach z y) : reach z (y+1) := by
    have inj : Injective (fun u : ZMod m => 3*u+1) :=
      fun _ _ e => three.mul_right_inj.mp (add_right_cancel e)
    have ⟨t,ht⟩ := Finite.surjective_of_injective inj y
    change 3*t+1=y at ht
    subst y
    have f (a : ZMod m) (ha : reach z a) : reach z (3*a+2) := by
      obtain ⟨c,hc⟩ := Finite.surjective_of_injective dblinj a
      change 2*c=a at hc
      subst a
      convert dbl _ (triple c (half c ha)) using 1
      ring
    convert f t (finite_closed _ _ inj triple _ hy) using 1
    ring
  have all (n : ℕ) : reach z (z+n) := by
    induction n with
    | zero => simp only [Nat.cast_zero,add_zero]; exact ⟨0,z.val,ZMod.natCast_zmod_val _,ZMod.natCast_zmod_val _⟩
    | succ n ih => rw [Nat.cast_succ,← add_assoc]; exact advance _ ih
  simpa using all (w-z).val

theorem bounded_steer [NeZero m] (odd : Odd m) (three : IsUnit (3:ZMod m)) :
    ∃ B : ℕ, ∀ z w : ZMod m, ∃ j ≤ B, ∃ x : ℕ, (x:ZMod m) = z ∧ (T^[j] x:ZMod m) = w := by
  have work (p : ZMod m × ZMod m) : ∃ j x : ℕ, (x:ZMod m) = p.1 ∧
      (T^[j] x:ZMod m) = p.2 := steer odd three p.1 p.2
  choose j x hx using work
  exact ⟨univ.sup j, fun z w => ⟨j (z,w),le_sup (mem_univ _),x (z,w),hx (z,w)⟩⟩

end AlternatingSieve

namespace AlternatingSieve
open Function Finset Filter
open scoped Classical
variable {m : ℕ} {S : Finset (ZMod m)} {h x y d : ℕ}

def Move (S : Finset (ZMod m)) (h x d : ℕ) :=
  Fuse h x (x+d) ∧ ¬ fixes S (jump h x d : ZMod m)

lemma periodic {α : Type*} {f : ℕ → α} {q : ℕ} (period : ∀ i u, f (i+q*u) = f i)
    (e : x ≡ y [MOD q]) : f x = f y := by
  have E (a : ℕ) : f a = f (a%q) := by
    simpa only [Nat.mod_add_div] using period (a%q) (a/q)
  rw [E x,E y,show x%q=y%q from e]

lemma fuse_period (e : x ≡ y [MOD 2^h]) : Fuse h x (x+d) ↔ Fuse h y (y+d) := by
  apply Iff.of_eq
  refine periodic (f := fun z => Fuse h z (z+d)) ?_ e
  intro i u
  rw [show i+2^h*u+d=i+d+2^h*u by omega]
  unfold Fuse
  rw [(lift h i u).1,(lift h (i+d) u).1,(lift h i u).2,(lift h (i+d) u).2]
  by_cases a : count h i = count h (i+d) <;> simp [a]

lemma cost_period (e : x ≡ y [MOD 2^h*m]) : (cost h x:ZMod m) = (cost h y:ZMod m) := by
  refine periodic (f := fun z => (cost h z:ZMod m)) ?_ e
  intro i u
  rw [mul_assoc]
  exact cost_shift m h i u

lemma end_period (e : x ≡ y [MOD 2^h*m]) : (T^[h] x:ZMod m) = (T^[h] y:ZMod m) := by
  refine periodic (f := fun z => (T^[h] z:ZMod m)) ?_ e
  intro i u
  rw [mul_assoc,(lift h i (m*u)).1]
  simp

lemma move_period (e : x ≡ y [MOD 2^h*m]) : Move S h x d ↔ Move S h y d := by
  unfold Move jump
  rw [fuse_period (d:=d) (e.of_dvd (dvd_mul_right _ _)),Int.cast_sub,Int.cast_sub,
    cost_period e,cost_period (e.add_right d)]

lemma pull_move (k u : ℕ) (move : Move S h (T^[k] x) (3^count k x*(m*u))) :
    Move S (k+h) x (2^k*(m*u)) := by
  have e (z : ℕ) : T^[k+h] z = T^[h] (T^[k] z) := by rw [add_comm,iterate_add_apply]
  obtain ⟨f,N⟩ := move
  obtain ⟨value,num⟩ := lift k x (m*u)
  constructor
  · unfold Fuse
    rw [e,e,count_add,count_add,value,num,f.1,f.2]
    exact ⟨rfl,rfl⟩
  · have eq : (jump (k+h) x (2^k*(m*u)) : ZMod m) =
        sign k x * (jump h (T^[k] x) (3^count k x*(m*u)) : ZMod m) := by
      unfold jump
      rw [cost_add,cost_add,value,sign_eq,sign_eq,num]
      push_cast
      rw [cost_shift]
      ring
    rw [eq]
    rcases sign_cases k x with a | a
    · simpa [a] using N
    · rw [a,Int.cast_neg,Int.cast_one,neg_one_mul]
      exact fun ha => N (fixes_neg ha)

noncomputable def covers (S : Finset (ZMod m)) (h d : ℕ) (v : ZMod m) :=
  (range (2^h)).filter fun i => ∃ z : ℕ, z ≡ i [MOD 2^h] ∧ (z:ZMod m) = v ∧ Move S h z d

lemma both_ways [NeZero m] (odd : Odd m) (depth : 4 ≤ h) (pattern : x%16=2)
    (shift : d%16=2) (delta : (d:ZMod m)=0) (N : ¬ fixes S 2)
    (small : x < 2^h) (fuse : Fuse h x (x+d)) :
    x ∈ covers S h d (-2) ∨ x+1 ∈ covers S h d (-1) := by
  have cop := (Nat.coprime_two_left.mpr odd).pow_left h
  have div : 16 ∣ 2^h := pow_dvd_pow 2 depth
  obtain ⟨z,e,a⟩ := Nat.chineseRemainder cop x (-2:ZMod m).val
  have base : (z:ZMod m) = -2 :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr a).trans (ZMod.natCast_zmod_val _)
  have f : Fuse h z (z+d) := (fuse_period e).mpr fuse
  have zp : z%16=2 := (show z%16=x%16 from e.of_dvd div).trans pattern
  have two : IsUnit (2:ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr odd)
  by_cases u : fixes S (jump h z d : ZMod m)
  · right
    have v : ¬ fixes S (jump h (z+1) d : ZMod m) := by
      intro b
      exact N ((diamond depth zp shift base delta two) ▸ fixes_sub u b)
    have g : Fuse h (z+1) (z+1+d) := by
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le depth
      have l := (left_four z zp).1.extend k
      have r := (right_four (z+d) (by omega)).1.extend k
      rw [← ek] at l r
      rw [show z+1+d=z+d+1 by omega]
      exact ⟨l.1.symm.trans (f.1.trans r.1),l.2.symm.trans (f.2.trans r.2)⟩
    have sm : x+1 < 2^h := by have := Nat.mod_eq_zero_of_dvd div; omega
    refine mem_filter.mpr ⟨mem_range.mpr sm,z+1,e.add_right 1,?_,g,v⟩
    rw [Nat.cast_add,Nat.cast_one,base]
    ring
  · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr small,z,e,base,f,u⟩)

lemma coverage [NeZero m] (odd : Odd m) (shift : d%16=2) (delta : (d:ZMod m)=0)
    (N : ¬ fixes S 2) :
    ∃ (h : ℕ) (v : ZMod m), 2^h ≤ 64 * #(covers S h d v) := by
  obtain ⟨h,hh,depth⟩ := ((displacement d).and (eventually_ge_atTop 4)).exists
  let bad := (range (2^h)).filter fun i => ¬ Fuse h i (i+d)
  have size : 64 * #bad ≤ 2^h := by
    have err : (∑ i ∈ range (2^h), fail h d i) = (#bad : ℝ) := by
      unfold bad
      rw [← sum_boole]
      apply sum_congr rfl
      intro i _
      unfold fail
      split_ifs <;> rfl
    rw [err] at hh
    exact_mod_cast (show 64 * (#bad : ℝ) ≤ (2:ℝ)^h by linarith)
  let A := covers S h d (-2)
  let B := covers S h d (-1)
  have enough : 2^h/16 ≤ #bad + (#A + #B) := by
    let C := B.image (fun i => i-1)
    have sub : (range (2^h/16)).image (fun i => 16*i+2) ⊆ bad ∪ (A ∪ C) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have sm := mem_range.mp hj
      have small : 16*j+2 < 2^h := by omega
      by_cases f : Fuse h (16*j+2) (16*j+2+d)
      · apply mem_union_right
        rcases both_ways odd depth (by omega) shift delta N small f with l|r
        · exact mem_union_left _ l
        · exact mem_union_right _ (mem_image.mpr ⟨_,r,rfl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr small,f⟩)
    have hcard := card_le_card sub
    rw [card_image_of_injective _ (by intro i j e; dsimp at e; omega),card_range] at hcard
    exact hcard.trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
  have div : 16 ∣ 2^h := pow_dvd_pow 2 depth
  have := Nat.mod_eq_zero_of_dvd div
  by_cases a : 2^h ≤ 64 * #A
  · exact ⟨h,-2,a⟩
  · exact ⟨h,-1,show 2^h ≤ 64*#B by omega⟩

end AlternatingSieve

/-! A positive fraction of the refinements of every progression admit a switch.
The fraction may depend on the odd modulus, but never on the starting progression. -/
namespace AlternatingSieve
open Function Finset Filter
open scoped Classical
variable {m : ℕ} {S : Finset (ZMod m)}

lemma odd_stride (odd : Odd m) (a : ℕ) : Odd (3^a*m) :=
  (Odd.pow (by decide : Odd (3:ℕ))).mul odd

lemma odd_fourth {t : ℕ} (ht : Odd t) : (2*t^4)%16 = 2 := by
  have a := Nat.odd_iff.mp ht
  have e : t%8=1 ∨ t%8=3 ∨ t%8=5 ∨ t%8=7 := by omega
  have b : t^4%8=1 := by
    rw [Nat.pow_mod]
    rcases e with e|e|e|e <;> rw [e]
  omega

lemma count_le (j z : ℕ) : count j z ≤ j := by
  induction j generalizing z with
  | zero => simp [count]
  | succ j ih =>
    rw [count]
    specialize ih (T z)
    split <;> omega

lemma tune (odd : Odd m) (k b j t : ℕ) (ht : (t:ZMod m) = (T^[k] b:ZMod m)) :
    ∃ c < 2^j, (T^[k+j] (b+2^k*(m*c)):ZMod m) = (T^[j] t:ZMod m) := by
  have co := Nat.coprime_two_left.mpr (odd_stride odd (count k b))
  have hr : t%2^j ∈ range (2^j) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  obtain ⟨c,hc,e⟩ := affine_permutation (co.pow_left j) (T^[k] b) hr
  refine ⟨c,mem_range.mp hc,?_⟩
  rw [Nat.add_comm k j,iterate_add_apply,(lift k b (m*c)).1,← mul_assoc]
  apply end_period
  refine (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_two_left.mpr odd).pow_left j)).mp ⟨e,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [ht]

lemma many_along (odd : Odd m) (h d w a : ℕ) :
    #(covers S h d w) ≤
      #((range (2^h)).filter fun i => Move S h (w+3^a*m*i) d) := by
  apply card_le_card_of_surjOn (fun i => (w+3^a*m*i)%2^h)
  intro x hx
  obtain ⟨hx',z,hz,zw,good⟩ := mem_filter.mp hx
  have co := (Nat.coprime_two_left.mpr (odd_stride odd a)).pow_left h
  obtain ⟨i,hi,e⟩ := affine_permutation co w hx'
  refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,e⟩
  apply (move_period (x:=z) _).mp good
  refine (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_two_left.mpr odd).pow_left h)).mp ⟨?_,?_⟩
  · exact hz.trans (show w+3^a*m*i ≡ x [MOD 2^h] from e.trans (Nat.mod_eq_of_lt (mem_range.mp hx')).symm).symm
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [zw]

noncomputable def switches (S : Finset (ZMod m)) (k b l d : ℕ) :=
  (range (2^l)).filter fun i => Move S (k+l) (b+2^k*m*i) d

lemma transfer {k b j c h d u : ℕ} (hc : c < 2^j)
    (div : d = 3^count (k+j) (b+2^k*(m*c)) * m * u) :
    #((range (2^h)).filter fun i => Move S h
      (T^[k+j] (b+2^k*(m*c))+3^count (k+j) (b+2^k*(m*c))*m*i) d) ≤
    #(switches S k b (j+h) (2^(k+j)*(m*u))) := by
  apply card_le_card_of_injOn (fun i => c+2^j*i)
  · intro i hi
    obtain ⟨hi',good⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · change c+2^j*i < 2^(j+h)
      rw [pow_add]
      have a := Nat.mul_le_mul_left (2^j) (show i+1 ≤ 2^h from mem_range.mp hi')
      rw [mul_add,mul_one] at a
      omega
    · let x := b+2^k*(m*c)
      have e : b+2^k*m*(c+2^j*i) = x+2^(k+j)*(m*i) := by
        dsimp [x]
        rw [pow_add]
        ring
      rw [e,← Nat.add_assoc]
      apply pull_move
      rw [(lift (k+j) x (m*i)).1,(lift (k+j) x (m*i)).2]
      rw [div] at good
      simpa only [x,mul_assoc] using good
  · intro i _ l _ eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^j) (Nat.add_left_cancel eq)

theorem supply [NeZero m] (odd : Odd m) (three : IsUnit (3:ZMod m)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (S : Finset (ZMod m)), ¬ fixes S 2 → ∀ k b : ℕ,
      ∃ l d : ℕ, 2^k*m ∣ d ∧ 2^l ≤ C * #(switches S k b l d) := by
  obtain ⟨B,hB⟩ := bounded_steer odd three
  refine ⟨2^B*64,by positivity,?_⟩
  intro S N k b
  let L := 3^(count k b+B)*m
  let d := 2*L^4
  have shift : d%16=2 := odd_fourth (odd_stride odd _)
  have delta : (d:ZMod m)=0 := by simp [d,L]
  obtain ⟨h,v,large⟩ := coverage odd shift delta N
  obtain ⟨j,hj,t,ht,hv⟩ := hB (T^[k] b) v
  obtain ⟨c,hc,hw⟩ := tune odd k b j t ht
  let x := b+2^k*(m*c)
  have bound : count (k+j) x ≤ count k b+B := by
    rw [count_add,(lift k b (m*c)).2]
    exact Nat.add_le_add_left ((count_le j _).trans hj) _
  have div : 3^count (k+j) x*m ∣ d :=
    (Nat.mul_dvd_mul_right (pow_dvd_pow 3 bound) m).trans
      ((dvd_pow_self L (by decide : 4 ≠ 0)).trans (dvd_mul_left _ _))
  obtain ⟨u,eu⟩ := div
  refine ⟨j+h,2^(k+j)*(m*u),⟨2^j*u,by rw [pow_add]; ring⟩,?_⟩
  rw [← hv,← hw] at large
  have many := many_along (S:=S) odd h d (T^[k+j] x) (count (k+j) x)
  have inc := many.trans (transfer (k:=k) (b:=b) hc eu)
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) hj) (large.trans (Nat.mul_le_mul_left _ inc))

end AlternatingSieve

/-! Read back the alternating value as defined in the statement, stopping at
the first occurrence of 1. This also handles the empty hitting set. -/
namespace AlternatingSieve
open Function Finset Filter OMA.S_oeis_a386437
open scoped Classical

def Good (x : ℕ) := ∃ i : ℕ, collatzStep^[i] x = 1

lemma no_hit {x : ℕ} (h : ¬ Good x) : a x = x := by
  have e : {i : ℕ | collatzStep^[i] x = 1} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun i hi => h ⟨i,hi⟩
  simp [a,steps,e,Nat.sInf_empty]

lemma hit {x : ℕ} (h : Good x) : collatzStep^[steps x] x = 1 :=
  Nat.sInf_mem (s:={i : ℕ | collatzStep^[i] x = 1}) h

lemma hit_before {x i : ℕ} (h : collatzStep^[i] x = 1) : steps x ≤ i :=
  Nat.sInf_le (s:={i : ℕ | collatzStep^[i] x = 1}) h

lemma next_good {x : ℕ} (ne : x ≠ 1) : Good x ↔ Good (collatzStep x) := by
  constructor
  · rintro ⟨i,h⟩
    cases i with
    | zero => exact (ne h).elim
    | succ i => exact ⟨i,by rwa [iterate_succ_apply] at h⟩
  · rintro ⟨i,h⟩
    exact ⟨i+1,by rw [iterate_succ_apply,h]⟩

lemma next_value {x : ℕ} (ne : x ≠ 1) (g : Good x) : a x = x - a (collatzStep x) := by
  have t := hit g
  have pos : steps x ≠ 0 := by
    intro e
    rw [e] at t
    exact ne t
  have size : steps x = steps (collatzStep x)+1 := by
    have le := hit_before (x:=x) (i:=steps (collatzStep x)+1)
      (by rw [iterate_succ_apply]; exact hit ((next_good ne).mp g))
    obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
    rw [e,iterate_succ_apply] at t
    have := hit_before t
    omega
  unfold a
  rw [sum_range_succ',size]
  simp only [iterate_succ_apply,iterate_zero_apply,pow_zero,one_mul,pow_succ,
    mul_neg_one,neg_mul,sum_neg_distrib]
  ring

lemma shortcut {x : ℕ} (large : 2 ≤ x) :
    (Good x ↔ Good (T x)) ∧ (Good x → a x = cost 1 x + sign 1 x * a (T x)) := by
  have ne : x ≠ 1 := by omega
  by_cases even : x%2=0
  · have eq : T x = collatzStep x := by simp [T,collatzStep,even]
    rw [eq]
    refine ⟨next_good ne,fun g => ?_⟩
    rw [next_value ne g]
    simp [sign,cost,even,sub_eq_add_neg]
  · have eq : collatzStep x = 3*x+1 := by simp [collatzStep,even]
    have big : collatzStep x ≠ 1 := by omega
    have eq' : T x = collatzStep (collatzStep x) := by
      rw [eq,T,if_neg even,collatzStep,if_pos (by omega)]
    rw [eq']
    refine ⟨(next_good ne).trans (next_good big),fun g => ?_⟩
    rw [next_value ne g,next_value big ((next_good ne).mp g)]
    simp [sign,cost,even,eq]
    ring

lemma expand (k x : ℕ) (large : 2^(k+1) ≤ x) :
    (Good x ↔ Good (T^[k] x)) ∧ (Good x → a x = cost k x + sign k x * a (T^[k] x)) := by
  induction k generalizing x with
  | zero => simp [sign,cost]
  | succ k ih =>
    rw [pow_succ] at large
    have pos := Nat.two_pow_pos (k+1)
    have ge : 2^(k+1) ≤ T x := by unfold T; split <;> omega
    obtain ⟨p,q⟩ := shortcut (x:=x) (by omega)
    obtain ⟨s,t⟩ := ih (T x) ge
    rw [iterate_succ_apply]
    refine ⟨p.trans s,fun g => ?_⟩
    rw [q g,t (p.mp g)]
    simp only [sign,cost]
    split <;> ring

lemma common {k x d : ℕ} (f : Fuse k x (x+d)) (large : 2^(k+1) ≤ x) :
    (Good x ↔ Good (x+d)) ∧ (Good x → a (x+d) = a x + jump k x d) := by
  obtain ⟨p,q⟩ := expand k x large
  obtain ⟨s,t⟩ := expand k (x+d) (by omega)
  rw [f.1] at p q
  have iff := p.trans s.symm
  refine ⟨iff,fun g => ?_⟩
  rw [q g,t (iff.mp g),sign_eq,sign_eq,f.2,jump]
  ring

end AlternatingSieve

/-! Simultaneous limiting proportions. No assumption of existence of natural
density is made for the basin of 1, or for any subset of that basin. -/
namespace AlternatingSieve
open Function Finset Filter
open scoped Classical

structure Horizon where
  u : Ultrafilter ℕ
  late : (u : Filter ℕ) ≤ atTop

noncomputable def hits (A : ℕ → Prop) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if A i then 1 else 0

noncomputable def freq (A : ℕ → Prop) (n : ℕ) : ℝ := hits A n / n

lemma hits_size (A : ℕ → Prop) (n : ℕ) : 0 ≤ hits A n ∧ hits A n ≤ n := by
  rw [hits,sum_boole]
  exact ⟨by positivity,by exact_mod_cast (card_filter_le _ _).trans_eq (card_range n)⟩

lemma freq_mem (A : ℕ → Prop) (n : ℕ) : freq A n ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨lo,hi⟩ := hits_size A n
  exact ⟨div_nonneg lo (Nat.cast_nonneg _),div_le_one_of_le₀ hi (Nat.cast_nonneg _)⟩

namespace Horizon
variable (U : Horizon)
noncomputable def mass (A : ℕ → Prop) : ℝ := limUnder (U.u:Filter ℕ) (freq A)

lemma limit (A : ℕ → Prop) : Tendsto (freq A) (U.u:Filter ℕ) (nhds (U.mass A)) := by
  obtain ⟨x,_,e⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).ultrafilter_le_nhds
      (U.u.map (freq A)) (by
        rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
        exact Eventually.of_forall (freq_mem A))
  rw [Ultrafilter.coe_map] at e
  have t : Tendsto (freq A) (U.u:Filter ℕ) (nhds x) := e
  rwa [mass,t.limUnder_eq]

lemma nonneg (A : ℕ → Prop) : 0 ≤ U.mass A :=
  ge_of_tendsto (U.limit A) (Eventually.of_forall fun n => (freq_mem A n).1)

lemma mono {A B : ℕ → Prop} (h : ∀ i, A i → B i) : U.mass A ≤ U.mass B := by
  apply le_of_tendsto_of_tendsto (U.limit A) (U.limit B)
  refine Eventually.of_forall fun n => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  specialize h i
  split_ifs <;> first | norm_num1; done | tauto

lemma full : U.mass (fun _ => True) = 1 := by
  apply tendsto_nhds_unique (U.limit _)
  apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono U.late] with n hn
  simp [freq,hits,hn.ne']

lemma empty : U.mass (fun _ => False) = 0 := by
  apply tendsto_nhds_unique (U.limit _)
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  exact Eventually.of_forall fun i => by simp [freq,hits]

lemma shift (A : ℕ → Prop) (d : ℕ) : U.mass (fun n => A (n+d)) = U.mass A := by
  have err (n : ℕ) : hits (fun i => A (i+d)) n + hits A d =
      hits A n + hits (fun i => A (i+n)) d := by
    have e (i j : ℕ) : hits A (i+j) = hits A j + hits (fun l => A (l+j)) i := by
      unfold hits
      rw [Nat.add_comm i j,sum_range_add]
      simp_rw [Nat.add_comm j]
    rw [add_comm,← e,Nat.add_comm,e]
  have zero := (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) d).mono_left U.late
  have e := (U.limit A).add zero
  have f := (U.limit A).sub zero
  rw [add_zero] at e
  rw [sub_zero] at f
  apply tendsto_nhds_unique (U.limit _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' f e
  · apply Eventually.of_forall
    intro n
    change hits A n / n - (d:ℝ)/n ≤ hits _ n / n
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [err n,(hits_size A d).2,(hits_size (fun i => A (i+n)) d).1]
  · apply Eventually.of_forall
    intro n
    change hits _ n / n ≤ hits A n / n + (d:ℝ)/n
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [err n,(hits_size A d).1,(hits_size (fun i => A (i+n)) d).2]

lemma congr {A B : ℕ → Prop} (h : ∀ᶠ n in atTop, A n ↔ B n) : U.mass A = U.mass B := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 h
  rw [← U.shift A d,← U.shift B d]
  exact congrArg U.mass (funext fun n => propext (hd _ (by omega)))

lemma add {A B C D : ℕ → Prop}
    (h : ∀ n, (if A n then (1:ℝ) else 0) + (if B n then 1 else 0) =
      (if C n then 1 else 0) + (if D n then 1 else 0)) :
    U.mass A + U.mass B = U.mass C + U.mass D := by
  apply tendsto_nhds_unique ((U.limit A).add (U.limit B))
  apply ((U.limit C).add (U.limit D)).congr'
  apply Eventually.of_forall
  intro n
  simp only [freq,hits,← add_div,← sum_add_distrib,h]

lemma union (A B : ℕ → Prop) : U.mass A + U.mass B =
    U.mass (fun n => A n ∨ B n) + U.mass (fun n => A n ∧ B n) := by
  apply U.add
  intro n
  by_cases a : A n <;> by_cases b : B n <;> simp [a,b]

lemma partition {ι : Type*} (s : Finset ι) (f : ι → ℕ → Prop) (A : ℕ → Prop)
    (h : ∀ n, (∑ i ∈ s, if f i n then (1:ℝ) else 0) = if A n then 1 else 0) :
    (∑ i ∈ s, U.mass (f i)) = U.mass A := by
  apply tendsto_nhds_unique (tendsto_finsetSum s (fun i _ => U.limit (f i)))
  apply (U.limit A).congr'
  apply Eventually.of_forall
  intro n
  simp only [freq,hits,← sum_div]
  rw [sum_comm]
  simp_rw [h]

end Horizon
end AlternatingSieve

namespace AlternatingSieve
open Function Finset Filter
open scoped Classical

lemma divisible_shift {q d : ℕ} (h : q ∣ d) (x : ℕ) : x+d ≡ x [MOD q] := by
  obtain ⟨i,rfl⟩ := h
  exact Nat.add_mul_mod_self_left _ _ _

lemma select_cell {q F n b : ℕ} (pq : 0 < q) (pF : 0 < F) (e : n ≡ b [MOD q]) :
    ∃ i < F, n ≡ b+q*i [MOD q*F] := by
  have a : n+q*F*b ≡ n [MOD q*F] := divisible_shift (dvd_mul_right _ _) _
  have ge : b ≤ n+q*F*b := (Nat.le_mul_of_pos_left b (Nat.mul_pos pq pF)).trans (by omega)
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' ge).mp (e.symm.trans (a.of_mul_right F).symm)
  refine ⟨i%F,Nat.mod_lt _ pF,a.symm.trans ?_⟩
  rw [show n+q*F*b=b+q*i by omega]
  exact ((Nat.mod_modEq i F).symm.mul_left' q).add_left b

namespace Horizon
variable (U : Horizon)

noncomputable def cell (q b : ℕ) (A : ℕ → Prop) : ℝ :=
  U.mass fun n => n ≡ b [MOD q] ∧ A n

lemma translate (q b d : ℕ) (A : ℕ → Prop) :
    U.cell q (b+d) A = U.cell q b (fun n => A (n+d)) := by
  unfold cell
  rw [← U.shift _ d]
  exact congrArg U.mass (funext fun n => propext (and_congr_left' ⟨
    Nat.ModEq.add_right_cancel' d,Nat.ModEq.add_right d⟩))

lemma same_cell {q b c : ℕ} (e : b ≡ c [MOD q]) (A : ℕ → Prop) :
    U.cell q b A = U.cell q c A := by
  unfold cell
  exact congrArg U.mass (funext fun n => propext (and_congr_left'
    ⟨fun h => h.trans e,fun h => h.trans e.symm⟩))

lemma refine_cell {q F : ℕ} (pq : 0 < q) (pF : 0 < F) (b : ℕ) (A : ℕ → Prop) :
    (∑ i ∈ range F, U.cell (q*F) (b+q*i) A) = U.cell q b A := by
  unfold cell
  apply U.partition
  intro n
  by_cases e : n ≡ b [MOD q] ∧ A n
  · obtain ⟨i,hi,he⟩ := select_cell pq pF e.1
    rw [sum_eq_single_of_mem i (mem_range.mpr hi),if_pos e,if_pos (And.intro he e.2)]
    intro j hj ne
    apply if_neg
    intro g
    apply ne
    have := (g.1.symm.trans he).add_left_cancel' b
    exact (this.mul_left_cancel' pq.ne').eq_of_lt_of_lt (mem_range.mp hj) hi
  · rw [if_neg e]
    apply sum_eq_zero
    intro i _
    exact if_neg fun h => e ⟨(h.1.of_mul_right F).trans (divisible_shift (dvd_mul_right _ _) b),h.2⟩

lemma all_cells {q : ℕ} (pq : 0 < q) (A : ℕ → Prop) :
    (∑ b ∈ range q, U.cell q b A) = U.mass A := by
  have h := U.refine_cell (by decide : 0<1) pq 0 A
  simpa [cell,Nat.ModEq,Nat.mod_one] using h

lemma cell_size {q : ℕ} (pq : 0 < q) (b : ℕ) :
    (q:ℝ) * U.cell q b (fun _ => True) = 1 := by
  have eq (i : ℕ) : U.cell q i (fun _ => True) = U.cell q 0 (fun _ => True) := by
    simpa using U.translate q 0 i (fun _ => True)
  have e := U.all_cells pq (fun _ => True)
  simp only [eq,sum_const,card_range,nsmul_eq_mul,U.full] at e
  rw [eq]
  exact e

lemma cell_bound {q : ℕ} (pq : 0 < q) (b : ℕ) (A : ℕ → Prop) :
    (q:ℝ) * U.cell q b A ≤ 1 := by
  rw [← U.cell_size pq b]
  exact mul_le_mul_of_nonneg_left (U.mono fun _ h => ⟨h.1,trivial⟩) (by positivity)

end Horizon
end AlternatingSieve

namespace AlternatingSieve
open Function Finset Filter OMA.S_oeis_a386437
open scoped Classical
variable {m : ℕ}

def tag (S : Finset (ZMod m)) (x : ℕ) := Good x ∧ (a x:ZMod m) ∈ S

def back (S : Finset (ZMod m)) (v : ZMod m) := S.image (fun z => z-v)

lemma back_mem (S : Finset (ZMod m)) (v z : ZMod m) : z ∈ back S v ↔ z+v ∈ S := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa using hx
  · exact fun h => mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩

lemma back_card (S : Finset (ZMod m)) (v : ZMod m) : #(back S v) = #S :=
  card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

lemma strict {S : Finset (ZMod m)} {v : ZMod m} (N : ¬ fixes S v) :
    #(S ∩ back S v) < #S := by
  by_contra! h
  have a : S ∩ back S v = S := eq_of_subset_of_card_le inter_subset_left h
  have b : S ∩ back S v = back S v := eq_of_subset_of_card_le inter_subset_right
    (by rwa [back_card])
  apply N
  intro z
  rw [← back_mem,b.symm.trans a]

namespace Horizon
variable (U : Horizon) (S R : Finset (ZMod m))

noncomputable def bias (k b : ℕ) : ℝ :=
  ((2^k*m:ℕ):ℝ) * (U.cell (2^k*m) b (tag S) - (#S:ℝ)/m * U.cell (2^k*m) b Good)

lemma bias_bound [NeZero m] (k b : ℕ) : U.bias S k b ≤ 1 := by
  have pm := NeZero.pos m
  unfold bias
  apply le_trans _ (U.cell_bound (q:=2^k*m) (by positivity) b (tag S))
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (by positivity) (U.nonneg _)))
    (Nat.cast_nonneg _)

lemma bias_empty (k b : ℕ) : U.bias (∅:Finset (ZMod m)) k b = 0 := by
  simp [bias,cell,tag,U.empty]

lemma bias_all [NeZero m] (k b : ℕ) : U.bias (univ:Finset (ZMod m)) k b = 0 := by
  have e : tag (univ:Finset (ZMod m)) = Good := by funext n; simp [tag]
  have ne : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp [bias,e,ZMod.card,ne]

lemma bias_sum [NeZero m] (k b l : ℕ) :
    (∑ i ∈ range (2^l), U.bias S (k+l) (b+2^k*m*i)) = (2:ℝ)^l * U.bias S k b := by
  have pm := NeZero.pos m
  unfold bias
  rw [show 2^(k+l)*m=(2^k*m)*2^l by rw [pow_add]; ring,← mul_sum,
    sum_sub_distrib,← mul_sum,U.refine_cell (by positivity) (by positivity),
    U.refine_cell (by positivity) (by positivity)]
  push_cast
  ring

lemma bias_shift [NeZero m] (k b l d : ℕ) (div : 2^k*m ∣ d) :
    (∑ i ∈ range (2^l), U.bias S (k+l) (b+2^k*m*i+d)) = (2:ℝ)^l * U.bias S k b := by
  simp_rw [show ∀ i, b+2^k*m*i+d=b+d+2^k*m*i from fun i => by omega]
  rw [U.bias_sum]
  unfold bias
  rw [U.same_cell (divisible_shift div b),U.same_cell (divisible_shift div b)]

lemma bias_add (k b : ℕ) : U.bias S k b + U.bias R k b =
    U.bias (S ∪ R) k b + U.bias (S ∩ R) k b := by
  let q := 2^k*m
  have h : U.cell q b (tag S) + U.cell q b (tag R) =
      U.cell q b (tag (S ∪ R)) + U.cell q b (tag (S ∩ R)) := by
    unfold cell
    rw [U.union]
    congr 1 <;> apply congrArg U.mass <;> funext n <;> apply propext <;>
      simp only [tag,mem_union,mem_inter] <;> tauto
  have size := congrArg (Nat.cast (R:=ℝ)) (card_union_add_card_inter S R)
  rw [Nat.cast_add,Nat.cast_add] at size
  unfold bias
  dsimp [q] at h
  rw [← mul_add,← mul_add,sub_add_sub_comm,sub_add_sub_comm,h,← add_mul,← add_mul,
    ← add_div,← add_div,size]

lemma bias_move {k b d : ℕ} (sw : Move S k b d) :
    U.bias S k (b+d) = U.bias (back S (jump k b d : ZMod m)) k b := by
  let q := 2^k*m
  have agree (n : ℕ) (large : 2^(k+1) ≤ n) (e : n ≡ b [MOD q]) :
      (Good n ↔ Good (n+d)) ∧ (tag S (n+d) ↔ tag (back S (jump k b d : ZMod m)) n) := by
    have f := (move_period e).mpr sw
    obtain ⟨g,h⟩ := common f.1 large
    refine ⟨g,?_⟩
    unfold tag
    rw [← g,back_mem]
    apply and_congr_right
    intro ok
    rw [h ok,Int.cast_add,jump,jump,Int.cast_sub,Int.cast_sub,
      cost_period e,cost_period (e.add_right d)]
  have g : U.cell q (b+d) Good = U.cell q b Good := by
    rw [U.translate]
    apply U.congr
    filter_upwards [eventually_ge_atTop (2^(k+1))] with n hn
    exact and_congr_right fun e => (agree n hn e).1.symm
  have t : U.cell q (b+d) (tag S) = U.cell q b (tag (back S (jump k b d : ZMod m))) := by
    rw [U.translate]
    apply U.congr
    filter_upwards [eventually_ge_atTop (2^(k+1))] with n hn
    exact and_congr_right fun e => (agree n hn e).2
  unfold bias
  rw [back_card,t,g]

end Horizon
end AlternatingSieve

/-! A union/intersection argument rules out positive limiting discrepancy. -/
namespace AlternatingSieve.Horizon
open Function Finset Filter
open scoped Classical
variable {m : ℕ} [NeZero m] (U : Horizon)

noncomputable def peak (S : Finset (ZMod m)) :=
  ⨆ p : ℕ × ℕ, U.bias S p.1 p.2

lemma le_peak (S : Finset (ZMod m)) (k b : ℕ) : U.bias S k b ≤ U.peak S := by
  apply le_ciSup (f:=fun p : ℕ × ℕ => U.bias S p.1 p.2) _ (k,b)
  refine ⟨1,?_⟩
  rintro _ ⟨p,rfl⟩
  exact U.bias_bound _ _ _

lemma drop_bound {S : Finset (ZMod m)} {D G : ℝ} {C : ℕ} (pC : 0 < C) (pG : 0 < G)
    (top : ∀ R : Finset (ZMod m), U.peak R ≤ D)
    (gap : ∀ R : Finset (ZMod m), #R < #S → U.peak R ≤ D - G)
    (many : ∀ k b : ℕ, ∃ l d : ℕ, 2^k*m ∣ d ∧ 2^l ≤ C * #(switches S k b l d)) :
    U.peak S < D := by
  apply lt_of_le_of_lt (b := D - G/(2*C)) _ (sub_lt_self _ (by positivity))
  apply ciSup_le
  rintro ⟨k,b⟩
  obtain ⟨l,d,div,count⟩ := many k b
  let W := switches S k b l d
  have cap (R : Finset (ZMod m)) (y : ℕ) : U.bias R (k+l) y ≤ D :=
    (U.le_peak R _ y).trans (top R)
  have pair (x : ℕ) (sw : Move S (k+l) x d) :
      U.bias S (k+l) x + U.bias S (k+l) (x+d) ≤ 2*D-G := by
    rw [U.bias_move S sw,U.bias_add]
    let B := back S (jump (k+l) x d : ZMod m)
    have sm : U.bias (S ∩ B) (k+l) x ≤ D-G :=
      (U.le_peak _ _ _).trans (gap _ (strict sw.2))
    exact (add_le_add (cap (S ∪ B) x) sm).trans_eq (by ring)
  have step (i : ℕ) (hi : i ∈ range (2^l)) :
      U.bias S (k+l) (b+2^k*m*i) + U.bias S (k+l) (b+2^k*m*i+d)
        ≤ 2*D - (if i ∈ W then G else 0) := by
    split
    · rename_i h
      exact pair _ (mem_filter.mp h).2
    · rw [sub_zero,two_mul]
      exact add_le_add (cap _ _) (cap _ _)
  have totals := sum_le_sum step
  rw [sum_add_distrib,U.bias_sum,U.bias_shift S k b l d div,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,← sum_filter] at totals
  have e : (range (2^l)).filter (· ∈ W) = W := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => (mem_filter.mp hi).1)
  rw [e,sum_const,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at totals
  have hcount : (2:ℝ)^l ≤ (C:ℝ)*#W := by exact_mod_cast count
  change U.bias S k b ≤ _
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^l)
  linarith only [mul_le_mul_of_nonneg_left totals (Nat.cast_nonneg (α:=ℝ) C),
    mul_le_mul_of_nonneg_right hcount pG.le]

theorem unbiased (odd : Odd m) (three : IsUnit (3:ZMod m)) (A : Finset (ZMod m)) :
    U.peak A ≤ 0 := by
  by_contra! h
  obtain ⟨R,_,hi⟩ := exists_max_image univ (fun S : Finset (ZMod m) => U.peak S) univ_nonempty
  have pos := h.trans_le (hi A (mem_univ A))
  let M := univ.filter (fun S : Finset (ZMod m) => U.peak S = U.peak R)
  obtain ⟨S,hs,small⟩ := exists_min_image M card ⟨R,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have eq := (mem_filter.mp hs).2
  have sPos := pos.trans_eq eq.symm
  have top (B : Finset (ZMod m)) : U.peak B ≤ U.peak S := (hi B (mem_univ _)).trans_eq eq.symm
  have ne : S ≠ ∅ := by
    intro e
    rw [e] at sPos
    exact sPos.not_ge (ciSup_le fun p => (U.bias_empty (m:=m) _ _).le)
  have proper : S ≠ univ := by
    intro e
    rw [e] at sPos
    exact sPos.not_ge (ciSup_le fun p => (U.bias_all (m:=m) _ _).le)
  have two : IsUnit (2:ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr odd)
  have N : ¬ fixes S 2 := fun f => (fixes_unit two f).elim ne proper
  let L := univ.filter (fun B : Finset (ZMod m) => #B < #S)
  have hL : L.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simpa using card_pos.mpr (nonempty_iff_ne_empty.mpr ne)⟩⟩
  obtain ⟨B,hB,maxB⟩ := exists_max_image L U.peak hL
  have lt : U.peak B < U.peak S := by
    apply lt_of_le_of_ne (top B)
    intro e
    exact ((mem_filter.mp hB).2).not_ge (small B (mem_filter.mpr ⟨mem_univ _,e.trans eq⟩))
  obtain ⟨C,pC,work⟩ := supply odd three
  refine lt_irrefl _ (U.drop_bound pC (sub_pos.mpr lt) top ?_ (work S N))
  intro V hV
  rw [sub_sub_cancel]
  exact maxB V (mem_filter.mpr ⟨mem_univ _,hV⟩)

theorem tag_bound (odd : Odd m) (three : IsUnit (3:ZMod m)) (A : Finset (ZMod m)) :
    U.mass (tag A) ≤ (#A:ℝ)/m * U.mass Good := by
  have pm := NeZero.pos m
  rw [← U.all_cells pm (tag A),← U.all_cells pm Good,mul_sum]
  apply sum_le_sum
  intro b _
  have h := (U.le_peak A 0 b).trans (U.unbiased odd three A)
  simp only [bias,pow_zero,one_mul] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (by positivity))

end AlternatingSieve.Horizon

/-! Sieve moduli with no factor 2 or 3. -/
namespace AlternatingSieve
open Finset
open scoped Classical

lemma large_sum (r : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 3 < p) ∧ r < ∑ p ∈ s, 1/(p:ℝ) := by
  let f : ℕ → ℝ := {p : ℕ | p.Prime}.indicator (fun n => 1/(n:ℝ))
  have pos (i : ℕ) : 0 ≤ f i := by
    unfold f
    rw [Set.indicator]
    split <;> positivity
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (f:=f) pos (c:=r+∑ i ∈ range 4, f i) ?_
  intro u
  let t := u ∪ range 4
  have sub : range 4 ⊆ t := subset_union_right
  have bound : ∑ p ∈ (t \ range 4), f p ≤ r := by
    specialize h ((t \ range 4).filter Nat.Prime) (by
      intro p hp
      obtain ⟨x,y⟩ := mem_filter.mp hp
      exact ⟨y,by have := (mem_sdiff.mp x).2; simp at this; omega⟩)
    rw [sum_filter] at h
    refine le_trans (sum_le_sum ?_) h
    intro i _
    by_cases pi : Nat.Prime i <;> simp [f,pi]
  apply (sum_le_sum_of_subset_of_nonneg (show u ⊆ t from subset_union_left) (fun i _ _ => pos i)).trans
  rw [← sum_sdiff sub]
  exact add_le_add_left bound _

lemma tiny_modulus (ε : ℝ) (pε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ IsUnit (3:ZMod m) ∧ (m.totient:ℝ)/m < ε := by
  obtain ⟨s,h,large⟩ := large_sum (-Real.log ε)
  let m := ∏ p ∈ s, p
  have pm : 0 < m := prod_pos fun p hp => (h p hp).1.pos
  have cop (x : ℕ) (hx : x.Prime) (le : x ≤ 3) : x.Coprime m := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.coprime_primes hx (h p hp).1).mpr (ne_of_lt (le.trans_lt (h p hp).2))
  have three : IsUnit (3:ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 3 m).mpr (cop 3 (by decide) le_rfl)
  refine ⟨m,pm,Nat.coprime_two_left.mp (cop 2 (by decide) (by decide)),three,?_⟩
  have e := congrArg (Rat.cast (K:=ℝ)) (Nat.totient_eq_mul_prod_factors m)
  have f : m.primeFactors = s := Nat.primeFactors_prod fun p hp => (h p hp).1
  rw [f] at e
  push_cast at e
  rw [e,mul_div_cancel_left₀ _ (by positivity : (m:ℝ) ≠ 0)]
  have less : Real.exp (∑ p ∈ s, -(1/(p:ℝ))) < ε := by
    rw [sum_neg_distrib]
    apply lt_of_lt_of_eq _ (Real.exp_log pε)
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_sum] at less
  apply lt_of_le_of_lt _ less
  apply prod_le_prod
  · intro p hp
    have ge : 1 ≤ (p:ℝ) := by exact_mod_cast (h p hp).1.one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ ge)
  · intro p _
    have z := Real.add_one_le_exp (-(1/(p:ℝ)))
    rw [one_div] at z ⊢
    linarith

end AlternatingSieve

namespace AlternatingSieve
open Function Finset Filter OMA.S_oeis_a386437
open scoped Classical

def largePrime (m n : ℕ) := ∃ p : ℕ, m < p ∧ p.Prime ∧ a n = (p:ℤ)

lemma Horizon.residue_mass (U : Horizon) {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    U.mass (fun n => (n:ZMod m) ∈ A) = (#A:ℝ)/m := by
  have pm := NeZero.pos m
  have each (z : ZMod m) : U.mass (fun n => (n:ZMod m) = z) = 1/(m:ℝ) := by
    have e : U.mass (fun n => (n:ZMod m) = z) = U.cell m z.val (fun _ => True) := by
      unfold cell
      apply congrArg U.mass
      funext n
      simp only [and_true,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    rw [e,eq_div_iff (by positivity),mul_comm,U.cell_size pm]
  rw [← U.partition A (fun z n => (n:ZMod m)=z) _]
  · simp_rw [each]
    rw [sum_const,nsmul_eq_mul]
    ring
  · intro n
    by_cases h : (n:ZMod m) ∈ A
    · rw [sum_eq_single_of_mem (n:ZMod m) h,if_pos h,if_pos rfl]
      exact fun _ _ ne => if_neg (Ne.symm ne)
    · rw [if_neg h]
      apply sum_eq_zero
      intro z hz
      apply if_neg
      intro e
      exact h (e.symm ▸ hz)

lemma Horizon.sieved (U : Horizon) {m : ℕ} [NeZero m] (odd : Odd m)
    (three : IsUnit (3:ZMod m)) : U.mass (largePrime m) ≤ 2*((m.totient:ℝ)/m) := by
  let A : Finset (ZMod m) := univ.image (fun z : (ZMod m)ˣ => (z:ZMod m))
  let B := fun n : ℕ => (n:ZMod m) ∈ A
  have size : #A = m.totient := by
    rw [show A=univ.image (fun z : (ZMod m)ˣ => (z:ZMod m)) from rfl,
      card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
  have sub (n : ℕ) (hn : largePrime m n) : tag A n ∨ B n := by
    obtain ⟨p,hp,prime,e⟩ := hn
    have cop : p.Coprime m :=
      prime.coprime_iff_not_dvd.mpr fun h => hp.not_ge (Nat.le_of_dvd (NeZero.pos m) h)
    have unit := (ZMod.isUnit_iff_coprime p m).mpr cop
    have mem : (a n:ZMod m) ∈ A := by
      rw [e,Int.cast_natCast]
      exact mem_image.mpr ⟨unit.unit,mem_univ _,unit.unit_spec⟩
    by_cases g : Good n
    · exact Or.inl ⟨g,mem⟩
    · rw [no_hit g,Int.cast_natCast] at mem
      exact Or.inr mem
  apply (U.mono sub).trans
  have h := U.union (tag A) B
  have s : U.mass B = (m.totient:ℝ)/m := by unfold B; rw [U.residue_mass,size]
  have ub := U.tag_bound odd three A
  rw [size] at ub
  have maxg : U.mass Good ≤ 1 := (U.mono (B:=fun _ => True) fun _ _ => trivial).trans_eq U.full
  have upper := mul_le_mul_of_nonneg_left maxg (by positivity : 0 ≤ (m.totient:ℝ)/m)
  linarith only [ub,upper,h,s,U.nonneg (fun n => tag A n ∧ B n)]

lemma distinct_bound (m n : ℕ) :
    ((P n).ncard:ℝ)/n ≤ ((m+1:ℕ):ℝ)/n + freq (fun i => largePrime m (i+1)) n := by
  let I := (range n).filter fun i => largePrime m (i+1)
  let J := I.image fun i => (a (i+1)).toNat
  have sub : P n ⊆ (↑(range (m+1) ∪ J) : Set ℕ) := by
    rintro p ⟨prime,k,hk,e⟩
    apply mem_union.mpr
    by_cases l : p ≤ m
    · exact Or.inl (mem_range.mpr (by omega))
    right
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    have eq : k-1+1=k := by omega
    refine mem_image.mpr ⟨k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),p,by omega,prime,?_⟩,?_⟩
    · rwa [eq]
    · simp [eq,e]
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at le
  have card : (P n).ncard ≤ m+1+#I := by
    have cmp := le.trans (card_union_le _ _)
    rw [card_range] at cmp
    exact cmp.trans (Nat.add_le_add_left card_image_le _)
  rw [freq,hits,sum_boole,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)

end AlternatingSieve

open Filter AlternatingSieve OMA.S_oeis_a386437

theorem OMA.solution : OMA.R_oeis_a386437_R1.H2 := by
  unfold OMA.R_oeis_a386437_R1.H2
  rw [tendsto_iff_ultrafilter]
  intro u late
  let U : Horizon := ⟨u,late⟩
  apply tendsto_order.mpr
  constructor
  · intro y hy
    exact Eventually.of_forall fun n => hy.trans_le (by positivity)
  intro ε hε
  obtain ⟨m,pm,odd,three,small⟩ := tiny_modulus (ε/2) (by positivity)
  have : NeZero m := ⟨pm.ne'⟩
  have upper := U.sieved odd three
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (m+1:ℕ)).mono_left late).add
    (U.limit (fun i => largePrime m (i+1)))
  rw [zero_add,U.shift] at lim
  filter_upwards [lim.eventually_lt_const (show U.mass (largePrime m) < ε by linarith)]
    with n hn
  exact lt_of_le_of_lt (distinct_bound m n) hn

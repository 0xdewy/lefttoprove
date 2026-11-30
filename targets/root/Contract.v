From Stdlib Require Import ZArith Strings.Byte.

Local Open Scope Z_scope.

(* Byte I/O interface for the first root milestone, one byte per call.
   read_byte returns a byte from 0 through 255, -1 at end of input, or -2 on
   failure. write_byte takes one byte and returns 0 when the host reports it
   written, or 1 on failure. Commands such as cat state their own contracts
   in terms of these results. *)
Inductive read_event :=
| NextByte (value : byte)
| EndOfInput
| ReadError.

Definition read_result (event : read_event) : Z :=
  match event with
  | NextByte value => Z.of_N (Byte.to_N value)
  | EndOfInput => -1
  | ReadError => -2
  end.

Definition write_result (written : bool) : Z := if written then 0 else 1.

(* Each root export forwards to the matching host import. Whenever the import
   runs from a state with an argument to a final state and result, the export
   does the same, returning the result unchanged. *)
Definition forwards {State Arg Result : Type}
    (export import : State -> Arg -> State -> Result -> Prop) : Prop :=
  forall state argument state' result,
    import state argument state' result -> export state argument state' result.

Example end_of_input_is_minus_one : read_result EndOfInput = -1.
Proof. reflexivity. Qed.

Example nul_reads_as_zero : read_result (NextByte Byte.x00) = 0.
Proof. reflexivity. Qed.

"""First-event analysis for a deterministic step on nonnegative integers."""

from dataclasses import dataclass
from typing import Callable, Literal, Optional, Union

from .rules import _natural


DEFAULT_MAX_BITS = 8192


@dataclass(frozen=True)
class Descent:
    tick: int
    value: int


@dataclass(frozen=True)
class Repetition:
    tick: int
    value: int
    entry_tick: int

    @property
    def period(self) -> int:
        return self.tick - self.entry_tick


@dataclass(frozen=True)
class Analysis:
    """The observed prefix includes tick zero and the exact stopping state."""

    deadline: int
    horizon: int
    max_bits: int
    states: tuple[int, ...]
    stop_reason: Literal["descent", "repetition", "horizon", "bit_limit"]
    witness: Optional[Union[Descent, Repetition]]

    @property
    def seed(self) -> int:
        return self.states[0]

    @property
    def ticks(self) -> int:
        return len(self.states) - 1

    @property
    def last_state(self) -> int:
        return self.states[-1]

    @property
    def answer(self) -> Literal["yes", "no", "unknown"]:
        """Did a strict descent occur by the original inclusive deadline?"""
        if self.stop_reason == "descent" and self.ticks <= self.deadline:
            return "yes"
        if self.stop_reason == "bit_limit" and self.ticks < self.deadline:
            return "unknown"
        # A repeat fixes the future. Otherwise we observed through the deadline.
        return "no"


def _validate_limits(deadline, horizon, max_bits, max_steps):
    _natural(deadline, "deadline")
    horizon = deadline if horizon is None else _natural(horizon, "horizon")
    if horizon < deadline:
        raise ValueError("horizon must be at least the deadline")
    if type(max_bits) is not int or max_bits < 1:
        raise ValueError("max_bits must be a positive integer")
    if max_steps is not None:
        _natural(max_steps, "max_steps")
    return horizon


def analyze(step: Callable[[int], int], seed: int, deadline: int, *,
            horizon: Optional[int] = None, max_bits: int = DEFAULT_MAX_BITS,
            max_steps: Optional[int] = None) -> Analysis:
    """Run until first descent below seed, repeat, width breach or horizon.

    The callable must return the same nonnegative integer on each use of a
    given input. A larger horizon can explain a miss without extending the deadline.
    The first state wider than max_bits is observed but never stepped from.
    An optional execution guard raises ValueError before exceeding max_steps.
    It never shortens the requested horizon or returns a partial analysis.
    """
    if not callable(step):
        raise ValueError("step must be callable")
    _natural(seed, "seed")
    horizon = _validate_limits(deadline, horizon, max_bits, max_steps)

    seen = {}
    states = [seed]
    witness = None
    while True:
        tick = len(states) - 1
        state = states[-1]
        if state.bit_length() > max_bits:
            reason = "bit_limit"
            break
        if state < seed:
            reason = "descent"
            witness = Descent(tick, state)
            break
        if state in seen:
            reason = "repetition"
            witness = Repetition(tick, state, seen[state])
            break
        if tick == horizon:
            reason = "horizon"
            break
        if tick == max_steps:
            raise ValueError(f"analysis requires more than {tick} steps. "
                             "Reduce the horizon or increase the step limit.")
        seen[state] = tick
        states.append(_natural(step(state), "step result"))

    return Analysis(deadline, horizon, max_bits, tuple(states), reason, witness)

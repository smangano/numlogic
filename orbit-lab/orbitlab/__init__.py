"""Exact integer rules and bounded orbit analysis."""

from .analysis import Analysis, Descent, Repetition, analyze
from .comparison import compare
from .generator import GeneratorConfig, generate_pair, sample_starts
from .pairs import describe_pair, replay_edit, rule_cost
from .rules import Rule

__all__ = [
    "Analysis", "Descent", "GeneratorConfig", "Repetition", "Rule",
    "analyze", "compare", "describe_pair", "generate_pair", "replay_edit", "rule_cost", "sample_starts",
]
